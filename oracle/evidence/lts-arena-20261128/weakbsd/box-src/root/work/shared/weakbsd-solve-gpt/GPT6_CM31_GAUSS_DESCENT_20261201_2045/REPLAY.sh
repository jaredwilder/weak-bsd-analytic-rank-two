#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_CM31_GAUSS_DESCENT_20261201_2045
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
BASE=$(cat "$S/GPT6_HASSE_DISK_20261201_2004/SUCCESS_LEAN_PATH")
export LEAN_PATH="$D:$S/GPT6_MOMENT1_20261201_1745:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_FRICKE_RIGIDITY_20261201_2024:$S/GPT6_CM31_REDUCED_COMPLETE_20261201_2035:$S/GPT6_CM_3TORSION_20261201_1929:$S/GPT6_GZK_FULLSTRIKE_20261201_1905:$S/GPT6_HEEGNER_SPLITTING_20261201_1914:$BASE:$LEAN_PATH"
cd "$BSD_REPO"
h=$(git rev-parse HEAD)
echo "PINNED_GIT=$h"
test "$h" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake env lean --version
if [ -s "$D/SHA256SUMS" ]; then
 (cd "$D"; sha256sum -c SHA256SUMS) > "$D/SHA256_CHECK.log" 2>&1 || { cat "$D/SHA256_CHECK.log"; exit 2; }
fi
if [ -s "$D/PEER_SHA256SUMS" ]; then
 (cd "$S"; sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log" 2>&1 || { cat "$D/PEER_SHA256_CHECK.log"; exit 2; }
fi
for M in ShearShort FormActionComp TrueGaussDescent31 FormActionSymm FullGaussClass31 AllFormsActualHeegner; do
 lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 ||
   { echo "BUILD_ERROR $M"; cat "$D/$M.replay.log"; exit 1; }
 if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then
   echo "BAD_AXIOM_OR_COMPILER_ERROR=$M"; exit 3
 fi
 grep -Fq 'depends on axioms:' "$D/$M.replay.log" ||
    { echo "NO_AXIOM_AUDIT=$M"; exit 4; }
 echo "KERNEL_CLEAN=$M"
done
set +e
lake env lean --root="$D" "$D/FullBSDGaussAttack.lean" > "$D/FullBSDGaussAttack.replay.log" 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ]; then
 echo "UNEXPECTED_FULL_SUCCESS: INDEPENDENT_MANUAL_AUDIT_REQUIRED"; exit 5
fi
grep -Fq 'Real.log t * FearlessExplicit2605.F t = 0' "$D/FullBSDGaussAttack.replay.log" || { echo "MISSING_REAL_H1_GATE"; exit 6; }
grep -Fq 'WeierstrassCurve.Affine.NumberField.WeakBSD E' "$D/FullBSDGaussAttack.replay.log" || { echo "MISSING_UNRESTRICTED_BSD_GATE"; exit 7; }
echo "REAL_E2605_TARGET=NOT_PROVED: exact H1=0 OPEN"
echo "ORIGINAL_UNRESTRICTED_BSD_TARGET=NOT_PROVED: universal rank matching OPEN"
if [ ! -s "$D/SHA256SUMS" ]; then
 (cd "$D" && sha256sum ShearShort.lean FormActionComp.lean TrueGaussDescent31.lean FormActionSymm.lean FullGaussClass31.lean AllFormsActualHeegner.lean FullBSDGaussAttack.lean REPLAY.sh > SHA256SUMS)
fi
if [ ! -s "$D/PEER_SHA256SUMS" ]; then
 (
 cd "$S"
 sha256sum    GPT6_CM31_REDUCED_COMPLETE_20261201_2035/ReducedClassAll.lean    GPT6_CM31_REDUCED_COMPLETE_20261201_2035/AllReducedAreActualHeegner.lean    GPT6_HEEGNER_SPLITTING_20261201_1914/Heegner31ProperEquivalence.lean    GPT6_CM_3TORSION_20261201_1929/CMClassRelease.lean    GPT6_HEEGNER_SCALE_20261201_2010/E2605HeegnerArithmeticRelease.lean  > "$D/PEER_SHA256SUMS"
 )
fi
(cd "$D" && sha256sum -c SHA256SUMS) > "$D/SHA256_CHECK.log"
(cd "$S" && sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log"
echo "RELEASE: 6 NEW KERNEL-CLEAN modules. Every positive definite D=-31 form properly equivalent via SL2(Z) to one of THREE ACTUAL E2605 conductor N=217152800 Heegner forms; true E2605 and global BSD attempts fail exactly at open mathematics."
