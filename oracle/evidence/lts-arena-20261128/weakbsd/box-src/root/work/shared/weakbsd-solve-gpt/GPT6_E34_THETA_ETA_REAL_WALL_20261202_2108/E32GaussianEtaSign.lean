import FearlessEvenFE
import Mathlib
/-!
Direct REAL E32 theta–eta kernel attack, not a BSD iff-wrapper.
Every Gaussian CM coefficient is a normalized parity-weighted
lattice sum; pair X with -X to extract a product of two 1D signed
theta functions. The finite arithmetic parity is verified by Lean.
The remaining Jacobi theta product identity is named and attacked
separately, NOT postulated or declared proved here.
-/
namespace E32EtaBridge
open FearlessEvenFE
set_option maxHeartbeats 1500000

/-- On genuine Gaussian normd coordinates, x odd y even, the two
orientations x and -x are exactly complementary. -/
theorem true_normd_negX_complement (x y:ℤ)
 (hx:x%2=1) (hy:y%2=0) :
  normdN x y ↔ ¬ normdN (-x) y := by
  unfold normdN
  omega

/-- Each pair (x,y) and (-x,y) contributes the signed odd factor.
This is the actual sign selection used in the level32 E32 CM q-form.
-/
theorem true_normd_pair_coeff (x y:ℤ)
 (hx:x%2=1) (hy:y%2=0) :
  (if normdN x y then x else 0) +
   (if normdN (-x) y then -x else 0) =
   (if (x+y)%4=1 then x else -x) := by
  have hn := true_normd_negX_complement x y hx hy
  have hnorm : normdN x y ↔ (x+y)%4=1 := by
    simp only [normdN,hx,hy,true_and]
  by_cases h : normdN x y
  · have hh:(x+y)%4=1 := hnorm.mp h
    have hn0: ¬normdN (-x) y := hn.mp h
    simp [h,hh,hn0]
  · have hh:(x+y)%4≠1 := fun hh => h (hnorm.mpr hh)
    have hp:normdN (-x) y := by
      by_contra hp
      exact h (hn.mpr hp)
    simp [h,hh,hp]

/-- Character exponent of the genuine Gaussian CM pair. -/
def true_theta_sign (x y:ℤ) : ℤ :=
  (( (x-1)/2 + y/2 ).negOnePow : ℤ)

/-- The selected theta-parity is precisely the Jacobi alternating
sign (-1)^(j+k) under x=2j+1,y=2k. -/
theorem true_theta_sign_eq_mod_four (x y:ℤ)
 (hx:x%2=1) (hy:y%2=0):
  true_theta_sign x y = if (x+y)%4=1 then 1 else -1 := by
  have he:x=2*((x-1)/2)+1 := by omega
  have hf:y=2*(y/2) := by omega
  let j:ℤ:=(x-1)/2+y/2
  by_cases hc:(x+y)%4=1
  · have hev : Even j := by
      refine ⟨j/2, by dsimp [j]; omega⟩
    rw [if_pos hc]
    simpa [true_theta_sign,j] using congrArg (fun z:ℤˣ=>(z:ℤ)) (Int.negOnePow_even j hev)
  · have hod : Odd j := by
      refine ⟨(j-1)/2, by dsimp [j]; omega⟩
    rw [if_neg hc]
    simpa [true_theta_sign,j] using congrArg (fun z:ℤˣ=>(z:ℤ)) (Int.negOnePow_odd j hod)

/-- TRUE pointwise 1D theta factor: a pair of conjugate Gaussian
coordinates sums to x*(-1)^((x-1)/2 + y/2). -/
theorem true_E32_odd_even_theta_pair (x y:ℤ)
 (hx:x%2=1) (hy:y%2=0):
  (if normdN x y then x else 0) +
   (if normdN (-x) y then -x else 0) =
    x * true_theta_sign x y := by
  rw [true_normd_pair_coeff x y hx hy,
      true_theta_sign_eq_mod_four x y hx hy]
  split_ifs <;> ring

#print axioms true_normd_negX_complement
#print axioms true_normd_pair_coeff
#print axioms true_theta_sign_eq_mod_four
#print axioms true_E32_odd_even_theta_pair
end E32EtaBridge
