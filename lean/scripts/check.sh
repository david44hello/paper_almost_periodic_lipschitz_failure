#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1:-} == --test ]]; then
    exec python3 -B scripts/audit.py --test
fi
python3 -B scripts/audit.py --scan
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
lake --no-cache build AlmostPeriodicLipschitzFailure RegistrySolution
lake env lean PrintAxioms.lean
python3 -B scripts/audit.py
lake --no-cache comparator --config comparator.json
echo "Verification passed."
