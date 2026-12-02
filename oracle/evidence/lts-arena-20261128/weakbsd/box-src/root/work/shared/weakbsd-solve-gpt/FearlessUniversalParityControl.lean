import FearlessUniversalFrickeControls
/-! An actual negative control for the signed central order detector. -/
namespace FearlessUniversalParityControl
open FearlessUniversalFrickeControls
open Complex

theorem E2605_no_even_order (L : ℂ→ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation (FearlessSquarefreeAnalytic.W 2605).toAffine L)
    (k : ℕ) : meromorphicOrderAt L 1 ≠ (2*k:ℕ) := by
  intro hk
  obtain ⟨K,r,hK,hr,hp,hvan,hne⟩ := E2605_finite_odd
  have he := meromorphicOrderAt_congr (hK.hasMeromorphicContinuation.unique hL 1)
  rw [hr,hk] at he
  have h : r=2*k := by exact_mod_cast he
  rw [h,pow_mul] at hp
  norm_num at hp

#print axioms E2605_no_even_order
end FearlessUniversalParityControl
