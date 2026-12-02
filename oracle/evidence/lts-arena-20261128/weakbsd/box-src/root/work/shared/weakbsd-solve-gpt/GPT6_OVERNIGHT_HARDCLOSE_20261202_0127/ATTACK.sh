#!/bin/bash
set -uo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D="$S/GPT6_OVERNIGHT_HARDCLOSE_20261202_0127"
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
export LEAN_PATH="$D:$S/GPT6_GEOMETRIC_DIRECT_STRIKE_20261201_2240:$S/GPT6_H1_HEEGNER_TRACE_STRIKE_20261201_2238:$S/GPT6_CM_3TORSION_20261201_1929:$S/GPT6_GZK_FULLSTRIKE_20261201_1905:$S/GPT6_HEEGNER_SPLITTING_20261201_1914:$S/GPT6_DIRECT_GZK_BARRIER_20261201_2042:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_CAMPAIGN_20261130:$S/GPT6_MIRACLE_CAMPAIGN_1830:$S/fearless-round3-build:$S/fearless-build:$S/fearless-campaign-build:$S:$LEAN_PATH"
cd "$BSD_REPO"
set +e
lake env lean --root="$D/EXPERIMENTAL" "$D/EXPERIMENTAL/HardClose.lean" > "$D/EXPERIMENTAL/HardClose.run.log" 2>&1
res=$?
echo "EXACT_TARGET_SHOT_EXIT=$res"
grep -E 'error:|Try this:|depends on axioms' "$D/EXPERIMENTAL/HardClose.run.log" | tail -n 40
if [ "$res" = 0 ] && ! grep -Eq 'sorryAx|axiom' "$D/EXPERIMENTAL/HardClose.run.log"; then echo 'REQUIRES_MANUAL_FULL_AXIOM_REVIEW'; else echo 'FULL_TARGET_NOT_KERNEL_CLOSED'; fi
