import Mathlib

/-!
# (Z) the exact gap of the E41 close, made precise + the ray integral every modular symbol is built from
(/solve step 14, Claude Opus 5.5)

1. `central_zero_iff`: for the bridge's own shape Λ = G·L with G(1) ≠ 0, the one open `hL1 : L 1 = 0`
   is EXACTLY Λ(1) = 0 (general).
2. `ray_exp`: ∫_{t>0} e(n(r + it)) dt = e(nr) / (2πn) for every n ≥ 1 and real r - the building block of
   {r, ∞}(f) = Σ a_n e(nr)/(2πn), on which the Manin-Drinfeld relation (TpFun.tp_fun CLEAN) is integrated.
-/

open Complex Real MeasureTheory

namespace RaySymbol

theorem central_zero_iff {L Λ G : ℂ → ℂ} (hΛ : ∀ s, Λ s = G s * L s) (hG1 : G 1 ≠ 0) :
    L 1 = 0 ↔ Λ 1 = 0 := by
  rw [hΛ]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.mp h).resolve_left hG1

/-- **The vertical-ray integral of one Fourier mode.** -/
theorem ray_exp (n : ℕ) (hn : 0 < n) (r : ℝ) :
    ∫ t : ℝ in Set.Ioi 0, Complex.exp (2 * π * I * n * (r + I * t)) =
      Complex.exp (2 * π * I * n * r) / (2 * π * n) := by
  have hsplit : ∀ t : ℝ, Complex.exp (2 * π * I * n * (r + I * t)) =
      Complex.exp (2 * π * I * n * r) * Complex.exp ((-(2 * π * n) : ℂ) * t) := by
    intro t
    rw [← Complex.exp_add]
    congr 1
    ring_nf
    rw [I_sq]
    ring
  simp_rw [hsplit]
  rw [integral_const_mul]
  have hre : ((-(2 * π * n) : ℂ)).re < 0 := by
    have : (0 : ℝ) < 2 * π * n := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    simpa using this
  rw [integral_exp_mul_complex_Ioi hre 0]
  have hne : (2 * π * n : ℂ) ≠ 0 := by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [Real.pi_ne_zero, this]
  push_cast
  field_simp
  simp

end RaySymbol

#print axioms RaySymbol.central_zero_iff
#print axioms RaySymbol.ray_exp
