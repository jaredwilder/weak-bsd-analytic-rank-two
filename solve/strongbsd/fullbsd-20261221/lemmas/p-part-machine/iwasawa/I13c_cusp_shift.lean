import Mathlib

/-- Rung 1 factorization: cusps differing by k mod 1 -> g2 = eps T^k g1 T^j. -/
theorem sl2_cusp_shift (g1 g2 : Matrix (Fin 2) (Fin 2) ℤ) (h1 : g1.det = 1) (h2 : g2.det = 1) (k : ℤ)
    (hz : g2 0 0 * g1 1 0 = (g1 0 0 + k * g1 1 0) * g2 1 0) :
    ∃ ε j : ℤ, (ε = 1 ∨ ε = -1) ∧ g2 = ε • (!![1, k; 0, 1] * g1 * !![1, j; 0, 1]) := by
  set M : Matrix (Fin 2) (Fin 2) ℤ := g1.adjugate * !![1, -k; 0, 1] * g2 with hMdef
  have hT : !![(1 : ℤ), k; 0, 1] * !![1, -k; 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hM : !![1, k; 0, 1] * g1 * M = g2 := by
    rw [hMdef, Matrix.mul_assoc, ← Matrix.mul_assoc g1, ← Matrix.mul_assoc g1, Matrix.mul_adjugate, h1,
      one_smul, Matrix.one_mul, ← Matrix.mul_assoc, hT, Matrix.one_mul]
  have h10 : M 1 0 = 0 := by
    rw [hMdef]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    linear_combination - hz
  have hdetM : M.det = 1 := by
    rw [hMdef, Matrix.det_mul, Matrix.det_mul, Matrix.det_adjugate, h1, h2]
    simp [Matrix.det_fin_two]
  have hd : M 0 0 * M 1 1 = 1 := by
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdetM; exact hdetM
  have hε := Int.eq_one_or_neg_one_of_mul_eq_one' hd
  refine ⟨M 0 0, M 0 0 * M 0 1, hε.imp And.left And.left, ?_⟩
  have hMform : M = M 0 0 • !![1, M 0 0 * M 0 1; 0, 1] := by
    rcases hε with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [e0, e1, h10]
  rw [← hM]
  conv_lhs => rw [hMform]
  rw [Matrix.mul_smul]

theorem sl2_cusp_shift' (g1 g2 : Matrix (Fin 2) (Fin 2) ℤ) (h1 : g1.det = 1) (h2 : g2.det = 1) (k : ℤ)
    (hz : g2 0 0 * g1 1 0 = (g1 0 0 + k * g1 1 0) * g2 1 0) :
    ∃ ε j : ℤ, (ε = 1 ∨ ε = -1) ∧ g2 = ε • (!![1, k; 0, 1] * g1 * !![1, j; 0, 1]) := by
  set M : Matrix (Fin 2) (Fin 2) ℤ := g1.adjugate * !![1, -k; 0, 1] * g2 with hMdef
  have hT : !![(1 : ℤ), k; 0, 1] * !![1, -k; 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hM : !![1, k; 0, 1] * g1 * M = g2 := by
    rw [hMdef, Matrix.mul_assoc, ← Matrix.mul_assoc g1, ← Matrix.mul_assoc g1, Matrix.mul_adjugate, h1,
      one_smul, Matrix.one_mul, ← Matrix.mul_assoc, hT, Matrix.one_mul]
  have h10 : M 1 0 = 0 := by
    rw [hMdef]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    linear_combination - hz
  have hdetM : M.det = 1 := by
    rw [hMdef, Matrix.det_mul, Matrix.det_mul, Matrix.det_adjugate, h1, h2]
    simp [Matrix.det_fin_two]
  have hd : M 0 0 * M 1 1 = 1 := by
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdetM; exact hdetM
  have hε := Int.eq_one_or_neg_one_of_mul_eq_one' hd
  refine ⟨M 0 0, M 0 0 * M 0 1, hε.imp And.left And.left, ?_⟩
  have hMform : M = M 0 0 • !![1, M 0 0 * M 0 1; 0, 1] := by
    rcases hε with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [e0, e1, h10]
  calc g2 = !![1, k; 0, 1] * g1 * M := hM.symm
    _ = !![1, k; 0, 1] * g1 * (M 0 0 • !![1, M 0 0 * M 0 1; 0, 1]) := by
        exact congrArg (fun X => !![1, k; 0, 1] * g1 * X) hMform
    _ = _ := Matrix.mul_smul _ _ _


#print axioms sl2_cusp_shift
#print axioms sl2_cusp_shift'
