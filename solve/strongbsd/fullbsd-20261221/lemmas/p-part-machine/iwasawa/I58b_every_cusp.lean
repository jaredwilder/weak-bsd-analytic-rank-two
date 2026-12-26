-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import Mathlib

open scoped MatrixGroups

/-- every rational number is the cusp gamma(infinity) = a/c of some gamma in SL2(Z) with c != 0:
take q = num/den in lowest terms and Bezout num * d - b * den = 1. -/
theorem exists_SL2_cusp (q : ℚ) :
    ∃ γ : SL(2, ℤ), γ 1 0 ≠ 0 ∧ ((γ 0 0 : ℤ) : ℚ) / ((γ 1 0 : ℤ) : ℚ) = q := by
  have hcop : Int.gcd q.num (q.den : ℤ) = 1 := by
    exact q.reduced
  have hb := Int.gcd_eq_gcd_ab q.num (q.den : ℤ)
  rw [hcop] at hb
  refine ⟨⟨!![q.num, -Int.gcdB q.num q.den; (q.den : ℤ), Int.gcdA q.num q.den], ?_⟩, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    push_cast at hb
    linear_combination -hb
  · simp [q.den_nz]
  · simp only [Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    push_cast
    exact Rat.num_div_den q

theorem exists_SL2_cusp' (q : ℚ) :
    ∃ γ : SL(2, ℤ), γ 1 0 ≠ 0 ∧ ((γ 0 0 : ℤ) : ℚ) / ((γ 1 0 : ℤ) : ℚ) = q := by
  have hcop : Int.gcd q.num (q.den : ℤ) = 1 := by
    exact q.reduced
  have hb := Int.gcd_eq_gcd_ab q.num (q.den : ℤ)
  rw [hcop] at hb
  refine ⟨⟨!![q.num, -Int.gcdB q.num q.den; (q.den : ℤ), Int.gcdA q.num q.den], ?_⟩, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    push_cast at hb
    linear_combination -hb
  · simp [q.den_nz]
  · simp [Rat.num_div_den]

#print axioms exists_SL2_cusp
#print axioms exists_SL2_cusp'
