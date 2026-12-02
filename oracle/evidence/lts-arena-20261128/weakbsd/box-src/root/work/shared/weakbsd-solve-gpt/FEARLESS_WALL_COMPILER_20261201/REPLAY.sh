#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
for m in OMAReductions/R_WeierstrassCurve_Affine_Rat_weakBSD_R2 OMAReductions/R_WeierstrassCurve_Affine_Rat_weakBSD_R3 WallRoutes WallCompiler WallBatch WallDAG DAGBatch FourRoutes CrossRoot ParityPrunedRoutes AdaptiveDAG AdaptiveBatch ActualParityControl AdaptiveControl DAGControls; do
  bash parity-build.sh "$m" > "$m.replay.log" 2>&1
  echo "BUILD_CLEAN=$m"
done
for pair in 'DAGReject:ROUTE_AXIOM_REJECT' 'WrongDAG:could not unify' 'AdaptiveReject:RULE_AXIOM_REJECT'; do
  m=${pair%%:*}; marker=${pair#*:}
  if bash parity-build.sh "$m" > "$m.replay.log" 2>&1; then
    echo "NEGATIVE_CONTROL_FAILED=$m"; exit 2
  fi
  grep -Fq "$marker" "$m.replay.log"
  echo "NEGATIVE_CONTROL_PASSED=$m"
done
grep -Fq 'AXIOM_PASS adaptive_positive' AdaptiveControl.replay.log
grep -Fq 'ADAPTIVE_COMPILED adaptive_R4 expanded=6 reused=1 leaves=3' AdaptiveBatch.replay.log
if bash parity-build.sh FinalStrike > FinalStrike.replay.log 2>&1; then
  grep -Fq 'FULL_TARGET_ACCEPT fearless_final_strike' FinalStrike.replay.log
  echo FULL_TARGET=CLEAN
else
  grep -Fq 'AXIOM_REJECT fearless_final_strike' FinalStrike.replay.log
  echo FULL_TARGET=OPEN
fi
echo 'DAG_CONTROLS=PASS'
