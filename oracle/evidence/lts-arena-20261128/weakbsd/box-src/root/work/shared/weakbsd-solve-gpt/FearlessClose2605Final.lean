import FearlessClose2605Upper
import FearlessSquarefreeMoments

namespace FearlessClose2605Final
open FearlessE2605 FearlessSquarefreeAnalytic FearlessSquarefreeMoments
theorem rank_exact : Module.finrank ℤ (W 2605).toAffine.Point = 3 :=
  FearlessClose2605Upper.rank_three

theorem squarefree_2605 : Squarefree (2605:ℕ) := by
  rw [show (2605:ℕ) = 5 * 521 by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide,(by norm_num : Nat.Prime 5).squarefree,(by norm_num : Nat.Prime 521).squarefree⟩

theorem exact_moment_close :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine ↔
      moment 2605 0 = 0 ∧ moment 2605 1 = 0 ∧
      moment 2605 2 = 0 ∧ moment 2605 3 ≠ 0 := by
  rw [weakBSD_iff_moments 2605 (by decide) (by decide) squarefree_2605 (by decide),rank_exact]
  constructor
  · rintro ⟨h,h3⟩
    exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h3⟩
  · rintro ⟨h0,h1,h2,h3⟩
    refine ⟨?_,h3⟩
    intro j hj
    interval_cases j <;> assumption

#print axioms rank_exact
#print axioms exact_moment_close
end FearlessClose2605Final
