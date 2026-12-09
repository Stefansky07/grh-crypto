#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
export PYTHONPATH="$ROOT${PYTHONPATH:+:$PYTHONPATH}"
export PATH="/workspace/scratch/lean-4.19.0.yfSbeOAD/lean-4.19.0-linux/bin:$PATH"
PY="$ROOT/.venv/bin/python"
"$PY" -c 'import pytest, hypothesis, sympy'
"$PY" -m pytest -q
(cd lean && lake build)
"$PY" scripts/check_lean_axioms.py
for script in benchmarks/scripts/bench_*.py; do
  [[ -e "$script" ]] || continue
  name="$(basename "$script" .py)"
  "$PY" "$script" --smoke --output "$ROOT/benchmarks/_runs/${name}_smoke"
done
printf 'E2E passed at %s\n' "$(git rev-parse --short HEAD)"
