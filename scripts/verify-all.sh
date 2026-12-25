#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
JOBS="${TRUTH_CORE_VERIFY_JOBS:-$(nproc)}"

usage() {
  echo "usage: $0 [--results-file FILE] [--shard INDEX/COUNT] [--record FILE]" >&2
  echo "  --results-file  verify only the result IDs listed in FILE (default: every result)" >&2
  echo "  --shard         verify only shard INDEX (0-based) of COUNT balanced shards" >&2
  echo "  --record        append the ledger key of each accepted result to FILE (verification_ledger.py)" >&2
  exit 2
}

RESULTS_FILE=""
SHARD=""
RECORD=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --results-file) [[ $# -ge 2 ]] || usage; RESULTS_FILE="$2"; shift 2 ;;
    --shard) [[ $# -ge 2 && "$2" =~ ^[0-9]+/[1-9][0-9]*$ ]] || usage; SHARD="$2"; shift 2 ;;
    --record) [[ $# -ge 2 ]] || usage; RECORD=(--record "$2"); shift 2 ;;
    *) usage ;;
  esac
done

if [[ -n "$RESULTS_FILE" ]]; then
  [[ -f "$RESULTS_FILE" ]] || { echo "missing results file: $RESULTS_FILE" >&2; exit 2; }
  mapfile -t results < <(sed '/^$/d' "$RESULTS_FILE")
else
  cargo build --locked --release --quiet -p truth --manifest-path "$ROOT/Cargo.toml"
  all_ids="$("$ROOT/target/release/truth" --root "$ROOT" results)"
  mapfile -t results < <(printf '%s\n' "$all_ids" | sed '/^$/d')
fi
if [[ -n "$SHARD" ]]; then
  SHARD_LIST="$(mktemp)"
  trap 'rm -f "$SHARD_LIST"' EXIT
  printf '%s\n' "${results[@]}" > "$SHARD_LIST"
  # Run the selector on its own so that a failure stops the script (a process substitution would
  # hide its exit status and silently verify nothing).
  shard_ids="$(python3 "$ROOT/scripts/affected_results.py" shard \
    --index "${SHARD%/*}" --count "${SHARD#*/}" --results-file "$SHARD_LIST")"
  mapfile -t results < <(printf '%s\n' "$shard_ids" | sed '/^$/d')
fi
if [[ ${#results[@]} -eq 0 ]]; then
  echo "verified 0 results"
  exit 0
fi

# Build every challenge and solution module in one Lake run first. The default target does not
# include the challenges, and parallel Comparator runs would otherwise race to write shared .olean
# files; afterwards each sandboxed `lake build` inside a run only replays finished builds.
module_ids="$(python3 "$ROOT/scripts/result_configs.py" --modules "${results[@]}")"
mapfile -t modules < <(printf '%s\n' "$module_ids")
if ! build_log="$(cd "$ROOT" && lake build "${modules[@]}" 2>&1)"; then
  printf '%s\n' "$build_log" >&2
  exit 1
fi

# Each result runs its own Comparator; scripts/verify_results.py runs JOBS of them at a time,
# buffers the output per result and exits non-zero when any result fails.
RUN_LIST="$(mktemp)"
trap 'rm -f "${SHARD_LIST:-}" "$RUN_LIST"' EXIT
printf '%s\n' "${results[@]}" > "$RUN_LIST"
# The Lake environment is the same for every result, so it is computed once here.
cd "$ROOT"
TRUTH_CORE_LAKE_ENV="$ROOT" lake env python3 "$ROOT/scripts/verify_results.py" --jobs "$JOBS" \
  --results-file "$RUN_LIST" "${RECORD[@]}"
