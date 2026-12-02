import Mathlib
open ArithmeticFunction
-- thinkbigger: family Hecke coeffs chi_n * hc are multiplicative for ANY multiplicative hc and Dirichlet char
theorem twistCoeff_mult {N : ℕ} (χ : DirichletCharacter ℤ N) (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative) :
    (ArithmeticFunction.pmul (⟨fun n => if n = 0 then 0 else χ n, by simp⟩ : ArithmeticFunction ℤ) f).IsMultiplicative := by
  refine IsMultiplicative.pmul ?_ hf
  refine ⟨by simp, fun {m n} hmn => ?_⟩
  simp only [coe_mk]
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  simp [hm.ne', hn.ne', Nat.cast_mul, map_mul]
#print axioms twistCoeff_mult
