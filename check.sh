#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake/check-oleans
lake env bash -c '
set -euo pipefail
export LEAN_PATH="$PWD/.lake/check-oleans:${LEAN_PATH:-}"
for m in FermatKernelReduction FermatPrimeBudget FermatCRTBudget FermatFrozenBridge FermatGlobalBudget FermatExactFrozen FermatPackedFibers FermatTotientBound FermatPowerTail FermatAnalyticSums FermatRadius FermatLogSaving FermatExceptionalSet FermatVonMangoldtBridge FermatFiniteTail FermatFiniteObstruction; do
  lean --root="$PWD" -o "$PWD/.lake/check-oleans/$m.olean" "$m.lean"
done
'
