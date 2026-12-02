import FormalConjectures.Millennium.BSD
import Mathlib
/-!
Constructive theorem: a central reflection sign alone permits arbitrarily
large vanishing order. This precisely identifies the extra arithmetic
information needed in a universal BSD proof.
-/
namespace GPT6Step02Unbounded

private theorem analytic_order_power (n : ℕ) :
    analyticOrderAt (fun z : ℂ => (z - 1)^n) 1 = n := by
  have ha : AnalyticAt ℂ (fun z : ℂ => (z - 1)^n) 1 := by fun_prop
  apply ha.analyticOrderAt_eq_natCast.mpr
  refine ⟨fun _ => 1, analyticAt_const, one_ne_zero, ?_⟩
  filter_upwards with z
  simp [smul_eq_mul]

private theorem power_reflection (r k : ℕ) (z : ℂ) :
    (2 - z - 1)^(r + 2*k) =
      (-1 : ℂ)^r * (z - 1)^(r + 2*k) := by
  rw [show (2 - z - 1 : ℂ) = (-1 : ℂ) * (z - 1) by ring, mul_pow]
  simp [pow_add, pow_mul]

theorem reflection_sign_allows_unbounded_vanishing (r M : ℕ) :
    ∃ (n : ℕ) (F : ℂ → ℂ),
      M < n ∧ (∀ z, AnalyticAt ℂ F z) ∧
      (∀ z, F (2 - z) = (-1 : ℂ)^r * F z) ∧
      analyticOrderAt F 1 = n := by
  let k := M + 1
  let n := r + 2*k
  let F : ℂ → ℂ := fun z => (z - 1)^n
  refine ⟨n, F, ?_, ?_, ?_, ?_⟩
  · dsimp [n,k]; omega
  · intro z
    dsimp [F]
    fun_prop
  · intro z
    dsimp [F, n]
    exact power_reflection r k z
  · exact analytic_order_power n

#print axioms reflection_sign_allows_unbounded_vanishing
end GPT6Step02Unbounded
