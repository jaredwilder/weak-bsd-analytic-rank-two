#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_CM31_REDUCED_COMPLETE_20261201_2035
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
export LEAN_PATH="$D:$S/GPT6_CM_3TORSION_20261201_1929:$S/GPT6_GZK_FULLSTRIKE_20261201_1905:$S/GPT6_HEEGNER_SPLITTING_20261201_1914:$LEAN_PATH"
cd "$BSD_REPO"
h=$(git rev-parse HEAD)
echo "PINNED_GIT=$h"
test "$h" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake env lean --version
if [ -s "$D/SHA256SUMS" ]; then
 (cd "$D"; sha256sum -c SHA256SUMS) > "$D/SHA256_CHECK.log" 2>&1 ||
   { cat "$D/SHA256_CHECK.log"; exit 2; }
fi
if [ -s "$D/PEER_SHA256SUMS" ]; then
 (cd "$S"; sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log" 2>&1 ||
   { cat "$D/PEER_SHA256_CHECK.log"; exit 2; }
fi
for M in ReducedClassAll AllReducedAreActualHeegner; do
 lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 ||
   { echo "BUILD_ERROR $M"; cat "$D/$M.replay.log"; exit 1; }
 if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then
   echo "BAD_AXIOM_OR_COMPILER_ERROR=$M"; exit 3
 fi
 grep -Fq 'depends on axioms:' "$D/$M.replay.log" ||
    { echo "NO_AXIOM_AUDIT=$M"; exit 4; }
 echo "KERNEL_CLEAN=$M"
done
if [ ! -s "$D/SHA256SUMS" ]; then
 (cd "$D" && sha256sum ReducedClassAll.lean AllReducedAreActualHeegner.lean REPLAY.sh > SHA256SUMS)
fi
if [ ! -s "$D/PEER_SHA256SUMS" ]; then
 (
 cd "$S"
 sha256sum    GPT6_HEEGNER_SPLITTING_20261201_1914/Heegner31ProperEquivalence.lean    GPT6_GZK_FULLSTRIKE_20261201_1905/HeegnerFormsToCMIdeals31.lean    GPT6_CM_3TORSION_20261201_1929/CMClassRelease.lean    GPT6_HEEGNER_SCALE_20261201_2010/E2605HeegnerArithmeticRelease.lean  > "$D/PEER_SHA256SUMS"
 )
fi
(cd "$D" && sha256sum -c SHA256SUMS) > "$D/SHA256_CHECK.log"
(cd "$S" && sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log"
echo "RELEASE: 2 new kernel-clean math modules; EVERY reduced D=-31 form enumerated and reduced by actual E2605 conductor Heegner form; ideal class correspondence/GZK/H1/fullBSD remain OPEN."
