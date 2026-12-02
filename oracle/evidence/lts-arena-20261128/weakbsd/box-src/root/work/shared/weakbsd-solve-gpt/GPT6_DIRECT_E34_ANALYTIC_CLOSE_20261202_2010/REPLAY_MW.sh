#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
ZDIR=$S/GPT6_DIRECT_E34_ANALYTIC_CLOSE_20261202_2010
source "$S/GPT62_GALOIS_FROB_CLOSE_20261202/ENV.sh"
export S ZDIR
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
[[ "$(git -C "$P" rev-parse HEAD)" == 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]]
(cd "$ZDIR"; sha256sum -c MW_SOURCE_SHA256SUMS)
(cd "$S"; sha256sum -c "$ZDIR/MW_PEER_SOURCE_SHA256SUMS")
export LEAN_PATH="$ZDIR:$S/FULL_BSD_DIAGONAL_HEIGHT_20261202_1922:$S/FULL_BSD_NERON_TATE_NORTHCOTT_20261202_1937:$S/FULL_BSD_DIRECT_GZK_STRIKE_20261202_1855:$S/FULL_BSD_NERON_TATE_20261202_1928:$LEAN_PATH"
for m in E34ProofPrefix E34Actual2Quotient E34TrueHeightDescentInput E34ActualMordellWeilNoSorry E34UnconditionalAlgebraicRankTwo E34ActualTwistAnalyticAttack; do
  echo "START $m"
  lake env bash -c 'export LEAN_PATH="$ZDIR:$LEAN_PATH"; lean --root="$ZDIR" -o "$ZDIR/$1.olean" "$ZDIR/$1.lean"' _ "$m" > "$ZDIR/$m.replay.log" 2>&1
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:|error\(|PANIC' "$ZDIR/$m.replay.log"; then cat "$ZDIR/$m.replay.log"; exit 1; fi
  echo "PASS $m"
done
for m in E34Actual2Quotient E34TrueHeightDescentInput E34ActualMordellWeilNoSorry E34UnconditionalAlgebraicRankTwo E34ActualTwistAnalyticAttack; do
  grep 'depends on axioms:' "$ZDIR/$m.replay.log" || { echo "No axiom audit: $m"; exit 1; }
done
echo 'E34_GENUINE_UNCONDITIONAL_MORDELL_WEIL_FINITEGEN_RANK2__KERNEL_REPLAY_PASS__BSD_ANALYTIC_OPEN'
