import FearlessGridWitness
import Mathlib
/-!
Fixed-point integer witness => rigorous real panel arithmetic.
No external float or native_decide is trusted, only the Lean-verifiable
integer inequalities in `FearlessGridWitness.Cell.valid`.
-/
namespace GPT6Strike
open FearlessGridWitness
set_option maxHeartbeats 10000000

private theorem s_pos : (0:ℝ) < (FearlessGridWitness.S:ℝ) := by
  norm_num [FearlessGridWitness.S]

private theorem s_int_div :
  (((FearlessGridWitness.S / 10000 : ℤ) : ℝ)) =
  ((FearlessGridWitness.S:ℝ)/10000) := by
  norm_num [FearlessGridWitness.S]

private theorem scale3 (s d delta m w : ℝ) (hs : 0 < s)
    (h : d*s^2 ≤ delta*(m-s/10000)*w) :
    d/s ≤ (delta/s)*(m/s -1/10000)*(w/s) := by
  have hs3 : 0 < s^3 := pow_pos hs _
  have hi : d*s^2/s^3 ≤ (delta*(m-s/10000)*w)/s^3 :=
    (div_le_div_iff_of_pos_right hs3).mpr h
  calc
    d/s = d*s^2/s^3 := by field_simp
    _ ≤ _ := hi
    _ = (delta/s)*(m/s -1/10000)*(w/s) := by field_simp

/-- Convert the integer record `valid` to its real scaled weighted-panel
inequality, preserving the correct branch of the sign-dependent lower bound. -/
theorem valid_cell_real_lower (v : FearlessGridWitness.Cell)
    (hv : FearlessGridWitness.valid v) :
    ((v.d:ℝ)/(FearlessGridWitness.S:ℝ)) ≤
      (((v.b-v.a:ℤ):ℝ)/(FearlessGridWitness.S:ℝ)) *
      ((((v.p-v.n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ)) - 1/10000) *
      (if 0 ≤ (((v.p-v.n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ)) - 1/10000
        then ((v.l:ℝ)/(FearlessGridWitness.S:ℝ))
        else ((v.u:ℝ)/(FearlessGridWitness.S:ℝ))) := by
  let S : ℝ := (FearlessGridWitness.S:ℝ)
  have hs : 0 < S := s_pos
  have hI : v.d * FearlessGridWitness.S^2 ≤
      (v.b-v.a)*(v.p-v.n-FearlessGridWitness.S/10000)*
        (if 0 ≤ v.p-v.n-FearlessGridWitness.S/10000 then v.l else v.u) := hv.2.2.2.2
  have hSign : (0 ≤ v.p-v.n-FearlessGridWitness.S/10000) ↔
      0 ≤ (((v.p-v.n:ℤ):ℝ))/S - 1/10000 := by
    have hh : (((v.p-v.n-FearlessGridWitness.S/10000:ℤ):ℝ)) =
      S * ((((v.p-v.n:ℤ):ℝ))/S - 1/10000) := by
      simp [S, s_int_div] <;> field_simp [show (FearlessGridWitness.S:ℝ) ≠ 0 from ne_of_gt s_pos] <;> ring
    constructor
    · intro h
      have hh' : (0:ℝ) ≤ ((v.p-v.n-FearlessGridWitness.S/10000:ℤ):ℝ) := by exact_mod_cast h
      rw [hh] at hh'
      exact (mul_nonneg_iff_of_pos_left hs).mp hh'
    · intro h
      have hh' : (0:ℝ) ≤ ((v.p-v.n-FearlessGridWitness.S/10000:ℤ):ℝ) := by
        rw [hh]
        exact mul_nonneg hs.le h
      exact_mod_cast hh'
  by_cases hcase : 0 ≤ v.p-v.n-FearlessGridWitness.S/10000
  · have hInt : v.d * FearlessGridWitness.S^2 ≤
        (v.b-v.a)*(v.p-v.n-FearlessGridWitness.S/10000)*v.l := by
      simpa only [if_pos hcase] using hI
    have hReal : (v.d:ℝ)*S^2 ≤
        (((v.b-v.a:ℤ):ℝ)) * ((((v.p-v.n:ℤ):ℝ))-S/10000) * (v.l:ℝ) := by
      have h := (Int.cast_le (R := ℝ)).mpr hInt
      simpa [S, s_int_div] using h
    have hh := scale3 S (v.d:ℝ) ((v.b-v.a:ℤ):ℝ) ((v.p-v.n:ℤ):ℝ) (v.l:ℝ) hs hReal
    rw [if_pos (hSign.mp hcase)]
    simpa [S] using hh
  · have hInt : v.d * FearlessGridWitness.S^2 ≤
        (v.b-v.a)*(v.p-v.n-FearlessGridWitness.S/10000)*v.u := by
      simpa only [if_neg hcase] using hI
    have hReal : (v.d:ℝ)*S^2 ≤
        (((v.b-v.a:ℤ):ℝ)) * ((((v.p-v.n:ℤ):ℝ))-S/10000) * (v.u:ℝ) := by
      have h := (Int.cast_le (R := ℝ)).mpr hInt
      simpa [S, s_int_div] using h
    have hh := scale3 S (v.d:ℝ) ((v.b-v.a:ℤ):ℝ) ((v.p-v.n:ℤ):ℝ) (v.u:ℝ) hs hReal
    have hr : ¬ 0 ≤ (((v.p-v.n:ℤ):ℝ))/S - 1/10000 := fun h => hcase (hSign.mpr h)
    rw [if_neg hr]
    simpa [S] using hh

#print axioms valid_cell_real_lower
end GPT6Strike
