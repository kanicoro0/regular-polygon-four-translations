#!/usr/bin/env bash
# From a fresh checkout, first run lake exe cache get.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
python3 construction/certificate.py
python3 construction/illustrate.py
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)([^[:alnum:]_]|$)' \
    FourTranslations.lean FourTranslations/*.lean verification/Statement.lean; then
  echo 'Unexpected proof shortcut or external implementation' >&2
  exit 1
fi
lake build
report=$(mktemp)
trap 'rm -f "$report"' EXIT
lake env lean -s 65536 verification/Statement.lean | tee "$report"
diff -u verification/axioms.txt "$report"
