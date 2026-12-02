#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535
"$D/env.sh" bash -c 'time lean --root=/root/work/shared/weakbsd-solve-gpt -o "$0/CoefficientPilot.olean" "$0/CoefficientPilot.lean"' "$D" > "$D/CoefficientPilot.log" 2>&1 || { tail -100 "$D/CoefficientPilot.log"; exit 1; }
if grep -Eq "sorryAx|error:" "$D/CoefficientPilot.log"; then tail -30 "$D/CoefficientPilot.log"; exit 1; fi
echo 'PILOT_KERNEL_VERIFIED'; tail -15 "$D/CoefficientPilot.log"
