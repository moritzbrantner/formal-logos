#!/usr/bin/env python3
"""Run scripts/verify-result.sh for a list of results, several at a time, in bounded memory.

`verify-all.sh` calls this after it has built every Challenge and Solution module. Most
Comparator runs need 1 to 2 GB, but a few exports with a large Mathlib closure need up to
13 GB, so a fixed number of parallel runs is either wasteful or runs out of memory. While
several run, this script watches their memory. It stops a run that exceeds its share, or the
largest one when the machine has less than the reserve left, and repeats it alone after all
others are done. Stopping early also keeps the .olean files the other runs read in memory.

A stopped run has no verdict and counts neither way. Every result is accepted or rejected by
one complete verify-result.sh run, and a rejection is final.
"""

from __future__ import annotations

import argparse
import os
import signal
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Callable

import verification_ledger

ROOT = Path(__file__).resolve().parent.parent
SCRIPT = ROOT / "scripts/verify-result.sh"
WATCH_SECONDS = 0.5
_PRINT = threading.Lock()


def available_mb() -> int | None:
    """The kernel's estimate of memory available without swapping; None where it has none."""
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) // 1024
    except OSError:
        pass
    return None


def group_memory_kb() -> dict[int, int]:
    """Private and shared-anonymous memory of each process group (not mapped .olean files)."""
    page_kb = os.sysconf("SC_PAGE_SIZE") // 1024
    groups: dict[int, int] = {}
    for entry in Path("/proc").iterdir():
        if entry.name.isdigit():
            try:
                group = int((entry / "stat").read_text().rpartition(")")[2].split()[2])
                _, resident, shared, *_ = (entry / "statm").read_text().split()
            except (OSError, ValueError, IndexError):
                continue  # The process ended while it was read.
            groups[group] = groups.get(group, 0) + (int(resident) - int(shared)) * page_kb
    return groups


class Verifier:
    def __init__(self, script: Path = SCRIPT, reserve_mb: int = 0, share_mb: int | None = None,
                 accepted: Callable[[str], None] = lambda result_id: None):
        self.script = script
        self.accepted = accepted
        self.reserve_mb = reserve_mb
        self.share_mb = share_mb
        self.lowest_mb: int | None = available_mb()
        self._lock = threading.Lock()
        self._running: dict[int, str] = {}
        self._stopped: set[str] = set()

    def run(self, result_id: str) -> bool | None:
        """Whether verify-result.sh accepted the result; None when it was stopped for memory."""
        start = time.monotonic()
        with self._lock:
            # Its own session, so that the whole process tree is one group.
            process = subprocess.Popen([str(self.script), result_id], stdin=subprocess.DEVNULL,
                                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
            self._running[process.pid] = result_id
        output = process.stdout.read().decode("utf-8", errors="replace")
        process.stdout.close()
        # Unregister before the process is reaped: until then its group ID cannot be reused.
        os.waitid(os.P_PID, process.pid, os.WEXITED | os.WNOWAIT)
        with self._lock:
            del self._running[process.pid]
            stopped = result_id in self._stopped
            self._stopped.discard(result_id)
        status = process.wait()
        seconds = time.monotonic() - start
        with _PRINT:
            if stopped and status != 0:
                print(f"stopped {result_id} after {seconds:.1f} s to free its memory; it runs again alone", flush=True)
                return None
            sys.stdout.write(output if output.endswith("\n") or not output else output + "\n")
            print(f"{'verified' if status == 0 else f'exit {status}'} {result_id} in {seconds:.1f} s", flush=True)
            if status == 0:
                self.accepted(result_id)
        return status == 0

    def _stop_largest(self, short: bool) -> None:
        """Stop the largest run if memory is short or if it exceeds its share."""
        memory = group_memory_kb()
        with self._lock:
            waiting = [group for group, result_id in self._running.items() if result_id not in self._stopped]
            # A single run gets all the memory there is; one that is being stopped frees some soon.
            if len(waiting) < 2 or len(waiting) < len(self._running):
                return
            largest = max(waiting, key=lambda group: memory.get(group, 0))
            if not short and (self.share_mb is None or memory.get(largest, 0) <= self.share_mb * 1024):
                return
            self._stopped.add(self._running[largest])
            os.killpg(largest, signal.SIGKILL)

    def _watch(self, done: threading.Event) -> None:
        while not done.wait(WATCH_SECONDS):
            available = available_mb()
            if available is not None:
                self.lowest_mb = min(self.lowest_mb or available, available)
                self._stop_largest(available < self.reserve_mb)

    def verify(self, result_ids: list[str], jobs: int) -> list[str]:
        """Verify every result and return the rejected ones."""
        done = threading.Event()
        watcher = threading.Thread(target=self._watch, args=(done,))
        watcher.start()
        try:
            with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
                verdicts = dict(zip(result_ids, pool.map(self.run, result_ids), strict=True))
            for result_id in [r for r, verdict in verdicts.items() if verdict is None]:
                verdicts[result_id] = self.run(result_id)
        finally:
            done.set()
            watcher.join()
        # `is not True`: a result without a verdict can never pass.
        failed = [result_id for result_id, verdict in verdicts.items() if verdict is not True]
        for result_id in failed:
            print(f"::error::Comparator verification failed for {result_id}", file=sys.stderr, flush=True)
        return failed


def main(argv: list[str] | None = None, script: Path = SCRIPT) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--jobs", type=int, required=True, help="Comparator runs at a time")
    parser.add_argument("--memory-reserve-mb", type=int, default=2048,
                        help="stop the largest of several runs when less memory than this is available")
    parser.add_argument("--memory-share-mb", type=int, default=4096,
                        help="stop one of several runs when it uses more memory than this")
    parser.add_argument("--results-file", required=True, help="result IDs, one per line")
    parser.add_argument("--record", help="append the ledger key of each accepted result to this file")
    args = parser.parse_args(argv)
    ids = [line.strip() for line in Path(args.results_file).read_text().splitlines() if line.strip()]
    # Taken before any result runs, from the binaries and sources of this checkout.
    keys = (verification_ledger.result_keys(ROOT, ids, verification_ledger.worker_env_home(ROOT))
            if args.record else {})

    def record(result_id: str) -> None:
        if result_id in keys:
            with open(args.record, "a", encoding="utf-8") as handle:
                handle.write(keys[result_id] + "\n")

    verifier = Verifier(script, args.memory_reserve_mb, args.memory_share_mb, record)
    failed = verifier.verify(ids, args.jobs)
    print(f"lowest available memory: {verifier.lowest_mb} MB")
    print(f"verified {len(ids) - len(failed)} of {len(ids)} results")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
