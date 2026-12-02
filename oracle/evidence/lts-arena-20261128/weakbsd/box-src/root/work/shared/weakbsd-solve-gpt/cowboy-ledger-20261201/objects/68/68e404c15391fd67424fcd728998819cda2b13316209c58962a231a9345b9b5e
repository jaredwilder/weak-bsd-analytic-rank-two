import FormalConjectures.Millennium.BSD
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.ModularForms.LFunction

/-! No pointwise Gamma-completion can satisfy reflection and a nonzero Dirichlet normalization. -/
open Complex Filter
open scoped Topology
namespace GPTWeakBSD
theorem pointwise_completion_forces_zero_nat
    (L Λ : ℂ → ℂ) (N ε : ℂ)
    (hcomp : ∀ s, Λ s = exp (log N * (s / 2)) * (Gammaℂ s / 2) * L s)
    (hreflect : ∀ s, Λ (2 - s) = ε * Λ s) (n : ℕ) :
    L (2 + (n : ℂ)) = 0 := by
  have hz : Λ (-(n : ℂ)) = 0 := by
    rw [hcomp]
    simp [Gammaℂ_def, Gamma_neg_nat_eq_zero]
  have hzero : Λ (2 + (n : ℂ)) = 0 := by
    simpa [hz, sub_neg_eq_add] using hreflect (-(n : ℂ))
  rw [hcomp] at hzero
  have hp : 0 < (2 + (n : ℂ)).re := by simp; positivity
  have hg : Gammaℂ (2 + (n : ℂ)) ≠ 0 := by
    rw [Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) (Gamma_ne_zero_of_re_pos hp)
    intro h
    exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (ofReal_ne_zero.mpr Real.pi_ne_zero)) ((cpow_eq_zero_iff _ _).mp h).1
  exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (exp_ne_zero _) (div_ne_zero hg (by norm_num)))

theorem no_pointwise_completion_of_dirichlet
    (a : ℕ → ℂ) (L Λ : ℂ → ℂ) (N ε : ℂ)
    (ha : a 1 ≠ 0) (hsum : LSeries.abscissaOfAbsConv a < ⊤)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries a s)
    (hcomp : ∀ s, Λ s = exp (log N * (s / 2)) * (Gammaℂ s / 2) * L s)
    (hreflect : ∀ s, Λ (2 - s) = ε * Λ s) : False := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hlim := (LSeries.tendsto_atTop hsum).comp ht
  have hz : (fun n : ℕ ↦ LSeries a (((n : ℝ) + 2 : ℝ) : ℂ)) = fun _ ↦ 0 := by
    funext n
    push_cast
    rw [← hL _ (by simp; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith), add_comm]
    exact pointwise_completion_forces_zero_nat L Λ N ε hcomp hreflect n
  change Tendsto (fun n : ℕ ↦ LSeries a (((n : ℝ) + 2 : ℝ) : ℂ)) atTop (nhds (a 1)) at hlim
  rw [hz] at hlim
  exact ha (tendsto_nhds_unique hlim tendsto_const_nhds)
/-- The actual functional-equation-pair interface used by reduction R2. -/
theorem no_strong_fe_pair_pointwise
    (a : ℕ → ℂ) (L : ℂ → ℂ) (N : ℕ) (P : WeakFEPair ℂ)
    (ha : a 1 ≠ 0) (hsum : LSeries.abscissaOfAbsConv a < ⊤)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries a s)
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hself : P.g = P.f)
    (hcomp : P.Λ = (fun s : ℂ ↦ exp (log (N : ℂ) * (s / 2)) *
        (Gammaℂ s / 2)) * L) : False := by
  apply no_pointwise_completion_of_dirichlet a L P.Λ (N : ℂ) P.ε ha hsum hL
  · intro s
    exact congrFun hcomp s
  · intro s
    have h := P.functional_equation s
    rw [hk, hP.symm_Λ_eq, hself, ← hP.Λ_eq] at h
    simpa only [Complex.ofReal_ofNat, smul_eq_mul] using h

/-- A pole-safe formulation: define the uncompleted function by multiplying
    the entire completed function by reciprocal Gamma, not the reverse. -/
theorem inverse_completion_recover_regular
    (L Λ : ℂ → ℂ) (N : ℂ)
    (h : ∀ s, L s = (exp (log N * (s / 2)) * (Gammaℂ s / 2))⁻¹ * Λ s)
    (s : ℂ) (hg : Gammaℂ s ≠ 0) :
    Λ s = exp (log N * (s / 2)) * (Gammaℂ s / 2) * L s := by
  rw [h s, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (exp_ne_zero _)
    (div_ne_zero hg (by norm_num))), one_mul]

/-- Reciprocal Gamma makes the uncompleted function entire even at the
    exceptional points where the naive pointwise product fails. -/
theorem inverse_completion_entire (Λ : ℂ → ℂ) (N : ℂ)
    (hΛ : Differentiable ℂ Λ) :
    Differentiable ℂ (fun s : ℂ ↦
      (exp (log N * (s / 2)) * (Gammaℂ s / 2))⁻¹ * Λ s) := by
  have he : Differentiable ℂ (fun s : ℂ ↦ exp (-(log N * (s / 2)))) := by fun_prop
  have hg := differentiable_Gammaℂ_inv
  have hform : (fun s : ℂ ↦ (exp (log N * (s / 2)) *
      (Gammaℂ s / 2))⁻¹ * Λ s) =
      fun s : ℂ ↦ exp (-(log N * (s / 2))) * (2 * (Gammaℂ s)⁻¹) * Λ s := by
    funext s
    simp [div_eq_mul_inv, exp_neg, mul_assoc, mul_left_comm, mul_comm]
  rw [hform]
  have hc : Differentiable ℂ (fun _ : ℂ ↦ (2 : ℂ)) := differentiable_const _
  exact (he.mul (hc.mul hg)).mul hΛ

#print axioms pointwise_completion_forces_zero_nat
#print axioms no_pointwise_completion_of_dirichlet
#print axioms no_strong_fe_pair_pointwise
#print axioms inverse_completion_recover_regular
#print axioms inverse_completion_entire
end GPTWeakBSD
