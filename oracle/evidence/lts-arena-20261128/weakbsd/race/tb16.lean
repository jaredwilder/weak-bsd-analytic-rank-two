import Mathlib
/-! THINK BIGGER s16 (Gamma0(N) for every eta-quotient curve): the S-side of ANY eta-quotient. For any finite set of
levels S (all positive) and ANY exponent function e, ∏ η(-1/(m z))^{e m} = ∏ ((√i)⁻¹ √(m z) η(m z))^{e m} on the
upper half-plane. With js15's T-side this is the whole transformation input of the Ligozat criterion. -/

open Complex ModularForm
open UpperHalfPlane hiding I
open scoped Real

theorem eta_neg_inv_mul (m : ℕ) (hm : 0 < m) (z : ℂ) (hz : 0 < z.im) :
    η (-1 / (m * z)) = (sqrt I)⁻¹ * (sqrt (m * z) * η (m * z)) := by
  have hmem : (m : ℂ) * z ∈ upperHalfPlaneSet := by
    show 0 < ((m : ℂ) * z).im
    rw [Complex.mul_im]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hm) hz
  have h := eta_comp_eq_csqrt_I_inv hmem
  simpa using h

theorem etaProd_S (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (e : ℕ → ℕ) (z : ℂ) (hz : 0 < z.im) :
    ∏ m ∈ S, η (-1 / (m * z)) ^ e m =
      ∏ m ∈ S, ((sqrt I)⁻¹ * (sqrt (m * z) * η (m * z))) ^ e m := by
  refine Finset.prod_congr rfl (fun m hmS => ?_)
  rw [eta_neg_inv_mul m (hS m hmS) z hz]

#print axioms etaProd_S
