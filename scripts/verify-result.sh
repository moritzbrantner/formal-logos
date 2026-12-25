#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  echo "usage: $0 <RESULT-ID>" >&2
  exit 2
fi

RESULT_ID="$1"
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CONFIG="$(python3 "$ROOT/scripts/result_configs.py" "$RESULT_ID")"
# The same verifier home as scripts/worker_env.py: TRUTH_CORE_VERIFIER_HOME, else
# `git config --local truthcore.verifierHome`, else ~/.cache/truth-core-verifier (#2176).
WORK="$(python3 "$ROOT/scripts/worker_env.py" --verifier-home)"

# Reject any permitted axiom outside docs/axiom-policy.md before running Comparator.
python3 - "$ROOT" "$CONFIG" <<'PY'
import json, sys
sys.path.insert(0, f"{sys.argv[1]}/scripts")
import corpus_records as corpus
error = corpus.permitted_axioms_error(json.load(open(sys.argv[2], encoding="utf-8")))
if error:
    sys.exit(f"{sys.argv[2]}: {error}")
PY

COMPARATOR_BIN="$WORK/rust-target/release/truth-core-comparator"
LEAN4EXPORT_BIN="$WORK/lean4export/.lake/build/bin/lean4export"
LANDRUN_BIN="$WORK/bin/landrun"
NANODA_BIN="$WORK/nanoda_lib/target/release/nanoda_bin"

for path in "$COMPARATOR_BIN" "$LEAN4EXPORT_BIN" "$LANDRUN_BIN" "$NANODA_BIN"; do
  if [[ ! -x "$path" ]]; then
    echo "missing verifier binary: $path" >&2
    echo "run scripts/bootstrap-verifier.sh first" >&2
    exit 2
  fi
done

# lean4export reads .olean files and must be built for the pinned Lean version.
if [[ -f "$WORK/lean4export/lean-toolchain" ]] &&
  [[ "$(tr -d '[:space:]' < "$WORK/lean4export/lean-toolchain")" != \
    "$(tr -d '[:space:]' < "$ROOT/lean-toolchain")" ]]; then
  echo "lean4export in $WORK was built for $(cat "$WORK/lean4export/lean-toolchain")," >&2
  echo "but lean-toolchain pins $(cat "$ROOT/lean-toolchain"); re-run scripts/bootstrap-verifier.sh" >&2
  exit 2
fi

export COMPARATOR_LEAN4EXPORT="$LEAN4EXPORT_BIN"
export COMPARATOR_LANDRUN="$LANDRUN_BIN"
export COMPARATOR_NANODA="$NANODA_BIN"

cd "$ROOT"
echo "==> verifying $RESULT_ID"
# verify-all.sh already runs inside `lake env` of this checkout.
if [[ "${TRUTH_CORE_LAKE_ENV:-}" == "$ROOT" ]]; then
  "$COMPARATOR_BIN" "$CONFIG"
else
  lake env "$COMPARATOR_BIN" "$CONFIG"
fi
