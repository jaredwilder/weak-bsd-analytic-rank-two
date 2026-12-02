#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_KERNEL_STRIKE_20261201_133x
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
cd "$P"
modules=(TailMonotone UniformE2605Tail KernelStrikeGrid E2605FarTail E2605FiniteReduction CellRealSound RowsCore RowsCertificate ExpCertificateCore LogCertificateCore E2605EndpointCertificate LogDyadicCertificate LogSharpTail LogSharpCertificate KernelRelease)
for name in "${modules[@]}"; do
  echo "=== $name ==="
  export MODULE="$name"
  lake env bash -c 'set -e; D=/root/work/shared/weakbsd-solve-gpt/GPT6_KERNEL_STRIKE_20261201_133x; export LEAN_PATH="$LEAN_PATH:/root/arena/solve/e13kern/olean:/root/work/shared/weakbsd-solve-gpt/fearless-jet-build:/root/work/shared/weakbsd-solve-gpt/fearless-campaign-build:/root/work/shared/weakbsd-solve-gpt/fearless-replay-build:/root/work/shared/weakbsd-solve-gpt:/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSE_20261201_1312:/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320:$D"; lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/$MODULE.olean" "$D/$MODULE.lean"' > "$D/$name.replay.log" 2>&1
  if grep -Eq 'sorryAx|error:' "$D/$name.replay.log"; then cat "$D/$name.replay.log"; exit 1; fi
  echo "PASS $name"
done
echo 'All production modules compiled without sorryAx or errors.'
