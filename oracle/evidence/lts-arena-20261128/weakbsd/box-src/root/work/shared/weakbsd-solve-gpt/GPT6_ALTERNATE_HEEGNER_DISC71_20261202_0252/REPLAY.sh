#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D="$S/GPT6_ALTERNATE_HEEGNER_DISC71_20261202_0252"
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
test "$(git -C "$BSD_REPO" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
export LEAN_PATH="$D:$LEAN_PATH"
cd "$BSD_REPO"
mods=(Reduced71Literal ActualSevenLevelHeegner71 LocalOrientation71 CM71AlternateRelease)
for M in "${mods[@]}"; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -65 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then echo "FAIL_AXIOM $M"; tail -65 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for T in \
 'reduced71_universal_finite_bound' \
 'trueReduced71_exact_seven' \
 'all_reduced_discriminant_minus71_are_in_seven' \
 'true_reduced_minus71_exact_count' \
 'true_CM71_root_conductor' \
 'true_CM71_Heegner_prime_splitting' \
 'all_seven_actual_level_Heegner71_form_certificates' \
 'actual_seven_level_Heegner71_cover_all_reduced_forms' \
 'actual_seven_level_Heegner71_properly_equivalent' \
 'evalRoot71' \
 'all_seven_CM71_ideals_use_same_oriented_cyclic_N' \
 'full_alternate_CM71_actual_E2605_Heegner_arithmetic_package'; do
  grep -Fq "$T' depends on axioms:" "$D"/*.replay.log || { echo "FAIL_MISSING_AXIOM_AUDIT $T"; exit 1; }
done
echo 'E2605_TRUE_SEVEN_CM71_HEEGNER_FORMS_SAME_ORIENTATION_KERNEL_PASS'
