#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535
"$D/env.sh" bash -c 'time lean --root=/root/work/shared/weakbsd-solve-gpt -o "$0/CMHistogram1000.olean" "$0/CMHistogram1000.lean"' "$D" > "$D/CMHistogram1000.log" 2>&1 || { tail -100 "$D/CMHistogram1000.log"; exit 1; }
if grep -Eq "sorryAx|error:" "$D/CMHistogram1000.log"; then tail -50 "$D/CMHistogram1000.log"; exit 1; fi
cat "$D/CMHistogram1000.log"
echo "WHOLE_ARRAY_1000_GAUSSIAN_CM_KERNEL_VERIFIED"
