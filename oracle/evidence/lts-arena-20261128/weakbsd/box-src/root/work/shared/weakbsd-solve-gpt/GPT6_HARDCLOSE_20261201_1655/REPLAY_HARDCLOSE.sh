#!/usr/bin/env bash
# Full fail-closed source replay of ALL 124 hard-close actual E2605 Lean modules.
# It takes as long as needed for exact kernel arithmetic. No sorryAx permitted.
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_HARDCLOSE_20261201_1655
source /root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555/ENV.sh
export LEAN_PATH="$D:/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535:$LEAN_PATH"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lean --version
# Sources and olean transcript are kept alongside the original receipt.
mods=(
  LinearTailMonotone TailBlock5000Core K5000Grid128 K5000TailAll128
  K5000ConditionalClose K5000HornerData K5000CMTableGate
  K5000CompleteActualTableHier K5000ActualTableToReal K5000AllSignedPanels
  K5000OneGZKClose K5000UnconditionalM3
  K5000OrderDichotomy K5000FirstMomentOnly PilotTailNode0
)
# Recompile in dependency-first order. Generators do not get trusted.
for prefix in K5000TailNodes K5000QNodes K5000Horner K5000Coeffs K5000Agg K5000SignedPanels; do
  case "$prefix" in
    K5000TailNodes) count=16 ;;
    K5000QNodes) count=17 ;;
    K5000Horner) count=16 ;;
    K5000Coeffs) count=40 ;;
    K5000Agg) count=4 ;;
    K5000SignedPanels) count=16 ;;
  esac
  for ((i=0;i<count;i++)); do mods+=("$(printf '%s_%02d' "$prefix" "$i")"); done
done
# Source already originally compiled; now audit strict integrity before re-run.
python3 "$D/AUDIT_HARDCLOSE.py"
for mod in "${mods[@]}"; do
  echo "BEGIN $mod"
  lake env lean --root="$D" -o "$D/$mod.olean" "$D/$mod.lean" > "$D/$mod.log" 2>&1 || {
    echo "LEAN_KERNEL_FAILED $mod"; tail -60 "$D/$mod.log"; exit 1;
  }
  python3 "$D/AUDIT_HARDCLOSE.py" > /dev/null || {
    echo "SORRY_OR_AXIOM_OR_RECEIPT_FAILED $mod"; exit 1;
  }
  echo "CLEAN $mod"
done
echo "CLEAN_ALL_124_MODULES"
echo "REPLAY_EXIT0_WITH_ZERO_SORRYAX"
echo "IMPORTANT: E2605 ONLY GZK-CONDITIONAL; UNRESTRICTED WEAK BSD REMAINS OPEN."
