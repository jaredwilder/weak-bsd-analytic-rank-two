#!/bin/bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
T=$S/GPT6_KERNEL_MARATHON_DIRECT_ONLY_20261202_2040
source "$T/ENV.sh"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$T" && sha256sum -c SHA256SUMS && sha256sum -c NEGATIVE_SHA256SUMS) | tee "$T/OWN_SHA256_CHECK.log"
(cd "$S" && sha256sum -c "$T/PEER_SOURCE_SHA256SUMS") | tee "$T/PEER_SHA256_CHECK.log"
mods=(H1TailGammaProbe H1TrueOneTermTailBound ActualE2605H1ExactFourierTail ActualE2605H1FullSeriesIdentity ActualE2605H1CertifiedTruncation ActualE2605H1FiniteTail500k)
for m in "${mods[@]}"; do
  echo "START $m"
  lake env lean --root="$T" -o "$T/$m.olean" "$T/$m.lean" > "$T/$m.replay.log" 2>&1 || { tail -100 "$T/$m.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$T/$m.replay.log"; then tail -100 "$T/$m.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $m"
done
python3 "$T/AUDIT.py" "$T"
for m in H1Refire E2605WeakBSDRefire UniversalBSDRefire; do
  set +e
  lake env lean --root="$T" "$T/negative/$m.lean" > "$T/negative/$m.replay.log" 2>&1
  code=$?
  set -e
  if ! grep -Fq 'sorryAx' "$T/negative/$m.replay.log"; then echo "MISSING_ROOT_REJECTION $m"; exit 1; fi
  echo "ORIGINAL_ROOT_REJECTED $m compiler_exit=$code"
done
echo 'SIX_E2605_H1_ANALYTIC_MODULES_CLEAN_AND_DIRECT_500K_ERROR_LT_1e-68__FULL_BSD_STILL_OPEN'
