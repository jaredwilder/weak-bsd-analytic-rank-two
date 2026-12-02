import FormalConjectures.Millennium.BSD
import Mathlib
namespace GPT62LocalOrder
theorem parity_does_not_determine_order (n : ℕ) :
    analyticOrderAt (fun z : ℂ => (z-1)^n) 1 = n ∧
    analyticOrderAt (fun z : ℂ => (z-1)^(n+2)) 1 = n+2 ∧
    (∀ z : ℂ, (2-z-1)^n = (-1 : ℂ)^n * (z-1)^n) ∧
    (∀ z : ℂ, (2-z-1)^(n+2) = (-1 : ℂ)^n * (z-1)^(n+2)) := by
  have ho (k : ℕ) : analyticOrderAt (fun z : ℂ => (z-1)^k) 1 = k := by
    have ha : AnalyticAt ℂ (fun z : ℂ => (z-1)^k) 1 := by fun_prop
    apply ha.analyticOrderAt_eq_natCast.mpr
    refine ⟨fun _ => 1, analyticAt_const, one_ne_zero, ?_⟩
    filter_upwards with z
    simp [smul_eq_mul]
  refine ⟨ho n, ho (n+2), ?_, ?_⟩
  · intro z
    rw [show 2-z-1 = (-1 : ℂ)*(z-1) by ring, mul_pow]
  · intro z
    rw [show 2-z-1 = (-1 : ℂ)*(z-1) by ring, mul_pow, pow_add (-1 : ℂ) n 2]
    ring
#print axioms parity_does_not_determine_order
end GPT62LocalOrder
