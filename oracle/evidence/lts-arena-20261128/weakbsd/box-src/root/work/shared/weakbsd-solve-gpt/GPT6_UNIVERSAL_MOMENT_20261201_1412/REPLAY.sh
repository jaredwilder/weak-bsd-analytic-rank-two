#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_UNIVERSAL_MOMENT_20261201_1412
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
cd "$P"
modules=(UniversalHeatMoment UniversalHeatEquiv SelmerHeatCertificate UniversalSlashEquiv FrickeMomentTarget ScaleInvariantMoment FrickeDescentClose UniversalKernelRelease)
for name in "${modules[@]}"; do
  echo "=== $name ==="
  export MODULE="$name"
  lake env bash -c 'set -e; D=/root/work/shared/weakbsd-solve-gpt/GPT6_UNIVERSAL_MOMENT_20261201_1412; export LEAN_PATH="$LEAN_PATH:/root/arena/solve/e13kern/olean:/root/work/shared/weakbsd-solve-gpt/fearless-jet-build:/root/work/shared/weakbsd-solve-gpt/fearless-round3-build:/root/work/shared/weakbsd-solve-gpt/fearless-campaign-build:/root/work/shared/weakbsd-solve-gpt/fearless-replay-build:/root/work/shared/weakbsd-solve-gpt/GPT6_CAMPAIGN_20261130:/root/work/shared/weakbsd-solve-gpt:/root/work/shared/weakbsd-solve-gpt/gpt6-close-20261201:/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSE_20261201_1312:/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320:/root/work/shared/weakbsd-solve-gpt/GPT6_KERNEL_STRIKE_20261201_133x:$D"; lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/$MODULE.olean" "$D/$MODULE.lean"' > "$D/$name.replay.log" 2>&1
  if grep -Eq 'sorryAx|error:' "$D/$name.replay.log"; then cat "$D/$name.replay.log"; exit 1; fi
  echo "PASS $name"
done
echo 'All 8 source modules recompiled without sorryAx or errors.'
