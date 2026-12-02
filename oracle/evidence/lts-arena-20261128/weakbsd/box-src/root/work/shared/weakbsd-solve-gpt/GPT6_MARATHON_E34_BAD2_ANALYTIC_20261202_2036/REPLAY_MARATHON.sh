#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
ZD=$S/GPT6_MARATHON_E34_BAD2_ANALYTIC_20261202_2036
source "$S/GPT62_GALOIS_FROB_CLOSE_20261202/ENV.sh"
export S ZD
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
[[ "$(git -C "$P" rev-parse HEAD)" == 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]]
(cd "$ZD"; sha256sum -c OWN_SOURCE_SHA256SUMS)
(cd "$S"; sha256sum -c "$ZD/PEER_SOURCE_SHA256SUMS")
export LEAN_PATH="$ZD:$S/GPT6_E34_LOCAL2_TRUE_REDUCTION_20261202_2038:$S/GPT6_CLAUDE_DIRECT_COMPLEX_MANIN_20261202_2010:$S:$LEAN_PATH"
while read -r m; do
  echo "START $m"
  lake env bash -c 'export LEAN_PATH="$ZD:$LEAN_PATH"; lean --root="$ZD" -o "$ZD/$1.olean" "$ZD/$1.lean"' _ "$m" > "$ZD/$m.replay.log" 2>&1
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:|error\(' "$ZD/$m.replay.log"; then cat "$ZD/$m.replay.log"; exit 1; fi
  echo "PASS $m"
done < "$ZD/MODULES.txt"
for m in E34ActualGoodOnly E34ActualNotMultOnly E34ActualEulerAtTwo E34RealBadTwoEulerClose E34AllNativeCoefficients E34ExactPrimitive136NativeLFunction E34OriginalHasseLSeriesIdentity E34ActualThetaEntireIndependent E34ActualAnalyticContinuationNoSorry; do
  grep 'depends on axioms:' "$ZD/$m.replay.log" || { echo "Missing direct axiom audit: $m"; exit 1; }
done
echo 'E34_REAL_RANK2_NATIVE_BAD2_ALLCOEFF_CHI136_HASSEWEIL_ANALYTIC_CONTINUATION_KERNEL_PASS__EXACT_CENTRAL_ORDER2_AND_ALL_CURVES_BSD_OPEN'
