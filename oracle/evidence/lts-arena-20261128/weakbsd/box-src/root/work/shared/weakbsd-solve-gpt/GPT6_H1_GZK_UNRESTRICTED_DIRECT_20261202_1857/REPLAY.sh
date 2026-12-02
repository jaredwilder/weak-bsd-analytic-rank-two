#!/bin/bash
set -euo pipefail
echo REPLAY_STARTED
S=/root/work/shared/weakbsd-solve-gpt
T=$S/GPT6_H1_GZK_UNRESTRICTED_DIRECT_20261202_1857
source "$T/ENV.sh"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$T" && sha256sum -c SHA256SUMS) | tee "$T/SHA256_CHECK.log"
(cd "$S" && sha256sum -c "$T/PEER_SHA256SUMS") | tee "$T/PEER_SHA256_CHECK.log"
mods=(ActualK71ThreeTorsionEigenBasis ActualK71ExactEigenlines ActualK71ExactEigenlineCard ActualKummerFrobeniusCosetRigidity ActualAffinePrimeLiftFixedField ActualUnconditionalPrimeLiftDetector ActualSelectedFrobScalarAllLifts ActualInverseFrobeniusAllLifts ActualUnconditionalBothFrobSigns)
for m in "${mods[@]}"; do
  echo "START $m"
  lake env lean --root="$T" -o "$T/$m.olean" "$T/$m.lean" > "$T/$m.replay.log" 2>&1 || { tail -100 "$T/$m.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$T/$m.replay.log"; then tail -100 "$T/$m.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $m"
done
python3 "$T/AUDIT.py" "$T"
