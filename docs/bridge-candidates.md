# Bridge candidates

Mode 3 of #415: propose statements that might compose into a derivation of an
underived root-path statement, rank them, and optionally try them in Lean.
The output is a list of **candidates**. It never writes corpus records. A
closed Lean goal is not a verified result and says nothing about the fidelity
of any reading (invariants 6 and 16); a goal that stays open is not a
refutation. An accepted bridge is recorded the usual way ([Bridges](bridges.md)):
inference, argument, frozen Challenge, Solution, result, binding, Comparator
and NanoDa. [Original PR #1210](https://github.com/moritzbrantner/formal-logos/pull/1210)

## Pipeline

```sh
# 1. Vocabulary: TruthCore constants mentioned by every statement declaration
#    (after lake build, under the heavy-job lock; ~15 s, ~5 GB).
python3 -c 'import json,glob; print("\n".join(sorted({json.load(open(f)).get("lean_declaration") or "" for f in glob.glob("corpus/statements/*.json")} - {""})))' > /tmp/decls.txt
flock /tmp/moenarch/truth-core-heavy.lock python3 scripts/worker_env.py -- \
  lake env lean --run scripts/StatementConstants.lean TruthCore /tmp/decls.txt > /tmp/constants.json

# 2. Targets and ranking (Rust, under a second).
cargo build --locked -p truth
target/debug/truth thickness --queue --json > /tmp/queue.json
target/debug/truth --json bridges --constants /tmp/constants.json \
  --queue-file /tmp/queue.json --targets 30 --top 3 > /tmp/bridges.json
target/debug/truth bridges --constants /tmp/constants.json --target STMT-EXISTING-IN-ACT-AT
```

## Ranking (`truth bridges`)

Each statement's vocabulary is the sorted set of TruthCore constants that
occur in its `lean_declaration`'s type and stored body, itself included;
nothing is unfolded. Single candidates rank by exact Jaccard similarity with
the target's set. Pairs and triples are formed from the best `--pool` singles
(default 12); each member must cover a target constant the others lack, and
they rank by the number of covered target constants, then Jaccard. Each
candidate lists its shared and missing target constants.

Excluded, with counts per target: the target itself, statements with the same
declaration, statements that already reach the target or are reached from it
through recorded arguments (premises and commitments), its `alternative_to`
and `attacks` rivals, and combinations whose members are already connected.
The Jaccard and BFS kernels are vendored from the owner's `rust-kernels`
(MIT) in `truth/src/kernels.rs` rather than depended on (invariant 19).

## Lean trial (removed)

An optional step tried each candidate in one throwaway Lean process (`scripts/bridge_trial.py` with `scripts/BridgeTrial.lean`). No workflow called it, and it was removed on 2026-12-11 (owner decision); it is in Git history. `truth bridge-experiments` and `truth discover` are the maintained ways to test a candidate.

## Limits

- Constant overlap is a weak signal. Model and control statements share their
  fork's vocabulary and rank high although they rarely serve as premises.
- Binder matching by name misses premises stated over differently named
  vocabulary, and quantifying unmatched binders can make a premise trivially
  strong; read `generalized` before taking a closure seriously.
- `bridges` reads the queue from a file rather than calling the thickness
  module in-process.
- No `exact?` or library search: it is costly with Mathlib imported.
