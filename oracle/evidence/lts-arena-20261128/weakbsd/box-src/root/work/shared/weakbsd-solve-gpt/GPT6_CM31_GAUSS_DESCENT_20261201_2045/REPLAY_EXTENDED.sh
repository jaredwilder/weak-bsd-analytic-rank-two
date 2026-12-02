#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_CM31_GAUSS_DESCENT_20261201_2045
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
test "$(git -C "$P" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
# Validate and rebuild ALL SIX previously certified Gauss-descent files,
# re-run TRUE E2605 and full original target as deliberate negative controls.
bash "$D/REPLAY.sh" > "$D/REPLAY.rebuild.log" 2>&1 ||
  { echo "INITIAL_SIX_FAILED"; cat "$D/REPLAY.rebuild.log"; exit 1; }
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
BASE=$(cat "$S/GPT6_HASSE_DISK_20261201_2004/SUCCESS_LEAN_PATH")
export LEAN_PATH="$D:$S/GPT6_MOMENT1_20261201_1745:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_FRICKE_RIGIDITY_20261201_2024:$S/GPT6_CM31_REDUCED_COMPLETE_20261201_2035:$S/GPT6_CM_3TORSION_20261201_1929:$S/GPT6_GZK_FULLSTRIKE_20261201_1905:$S/GPT6_HEEGNER_SPLITTING_20261201_1914:$BASE:$LEAN_PATH"
cd "$BSD_REPO"
if [ -s "$D/EXTENDED_SHA256SUMS" ]; then
 (cd "$D"; sha256sum -c EXTENDED_SHA256SUMS) > "$D/EXTENDED_SHA256_CHECK.log" 2>&1 ||
   { cat "$D/EXTENDED_SHA256_CHECK.log"; exit 2; }
fi
for M in ReducedInequiv31 HeegnerClassesExactThree; do
 lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 ||
   { echo "BUILD_ERROR $M"; cat "$D/$M.replay.log"; exit 3; }
 if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then
   echo "BAD_AXIOM_OR_COMPILER_ERROR=$M"; exit 4
 fi
 grep -Fq 'depends on axioms:' "$D/$M.replay.log" ||
    { echo "NO_AXIOM_AUDIT=$M"; exit 5; }
 echo "KERNEL_CLEAN=$M"
done
if [ ! -s "$D/EXTENDED_SHA256SUMS" ]; then
 (cd "$D" && sha256sum ReducedInequiv31.lean HeegnerClassesExactThree.lean REPLAY_EXTENDED.sh > EXTENDED_SHA256SUMS)
fi
(cd "$D" && sha256sum -c EXTENDED_SHA256SUMS) > "$D/EXTENDED_SHA256_CHECK.log"
echo "RELEASE: 8/8 new Lean kernel-clean math modules, all positive definite D=-31 integral forms admit one of 3 actual E2605 conductor Heegner representatives and ALL THREE ARE PAIRWISE PROPERLY INEQUIVALENT. Actual E2605 H1, GZK, unrestricted BSD OPEN."
