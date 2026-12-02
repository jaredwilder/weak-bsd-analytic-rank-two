#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_RANKONE_OBSTRUCTION_20261201_1903
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
cd "$P"
source /root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555/ENV.sh
export LEAN_PATH="/root/work/shared/weakbsd-solve-gpt/FEARLESS_PROOF_HARNESS_20261201:/root/work/shared/weakbsd-solve-gpt/GPT6_CAMPAIGN_20261130:/root/work/shared/weakbsd-solve-gpt/fearless-round3-build:/root/work/shared/weakbsd-solve-gpt/GPT6_HARDCLOSE_20261201_1655:$D:$LEAN_PATH"
modules=(CyclicQuotient TwoSelmerObstruction UniversalSelmerRankOneGate ExactTwoIndex32 OneGeneratorRankGap KernelRankOneRelease RankOneGateHarness RankOneSafetyProbe)
for name in "${modules[@]}"; do
  echo "COMPILE $name"
  if ! lake env lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/$name.olean" "$D/$name.lean" > "$D/$name.replay.log" 2>&1; then
     echo "REPLAY_FAIL $name"; tail -65 "$D/$name.replay.log"; exit 1
  fi
  if grep -Eq 'error:' "$D/$name.replay.log"; then
     echo "LOG_ERROR $name"; tail -50 "$D/$name.replay.log"; exit 1
  fi
  if [[ "$name" != 'RankOneSafetyProbe' ]] && grep -q 'sorryAx' "$D/$name.replay.log"; then
     echo "UNEXPECTED_SORRYAX $name"; exit 1
  fi
  echo "KERNEL_PASS $name"
done
# Positive controls MUST close; no phantom pass.
for goal in gate_control_quotient32 gate_control_torsion4 gate_control_onepoint gate_control_universal gate_control_M3 gate_control_order; do
  if ! grep -q "GATE_PROBE name=$goal proved=true" "$D/RankOneGateHarness.replay.log"; then
    echo "POSITIVE_CONTROL_FAILED $goal"; exit 1
  fi
done
# Hard goals MUST NOT be claimed unless a genuine theorem and axiom audit
# were produced. This campaign currently finds no proof for any of the three.
for goal in GATE_NOT_PROVED_exact_first_moment GATE_NOT_PROVED_rankone_index GATE_NOT_PROVED_full_original_BSD; do
  if ! grep -q "GATE_PROBE name=$goal proved=false" "$D/RankOneGateHarness.replay.log"; then
    echo "HARD_GOAL_STATE_CHANGED_INSPECT $goal"; exit 1
  fi
done
# Intentionally prove that the *original* source theorem remains sorry-backed.
grep -q '^ORIGINAL_TARGET_REJECTED_HAS_SORRYAX' "$D/RankOneSafetyProbe.replay.log"
grep -q "'gate_control_quotient32' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$D/RankOneSafetyProbe.replay.log"
echo "REPLAY_8_OF_8_PASSED"
echo "POSITIVE_CONTROLS_6_OF_6_CLEAN"
echo "HARD_GATES_3_OF_3_REMAIN_OPEN"
echo "SOURCE_TARGET_SORRYAX_NEGATIVE_CONTROL_REJECTED"
echo "NO_UNCONDITIONAL_BSD_PROOF_OR_SUBMISSION"
