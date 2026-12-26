import OAI.NumberTheory.Transcendence.MixedTate.Modular.Detection

/-! LCCusp1 (615217b5, cowboy ride volley 4): EVERY CUSP SYMBOL IS A MODULAR SYMBOL.
The cusp symbol at a rational q (the Eichler integral from the cusp ∞ to the cusp q) equals `symbol γ f` for any γ in
SL₂(ℤ) whose first column is (numerator, denominator) of q. Reason: the library's cocycle `eConst A f` does not change
when A is multiplied on the right by an upper-triangular rational matrix (those fix the cusp ∞), and
    γ = U(a/m) · S · B(m, d, 1/m)      for γ = [[a, b], [m, d]], m ≠ 0.
Use: Manin's Hecke identity holds for every γ in SL₂(ℤ), so it bounds the denominators of ALL cusp symbols, which are
the coefficients of the Mazur–Tate elements. -/

namespace FullBSDQ.LCCusp

open OAI.NumberTheory.Transcendence.MixedTate.Modular

/-- The cusp symbol of `f` at the rational cusp `q` (same definition as `FullBSDQ.LCcuspSym`). -/
noncomputable def cuspSym (q : ℚ) (f : UpperHalfPlane → ℂ) : ℂ :=
  eConst (Bmat 1 q 1 * qsl ModularGroup.S) f

/-- Right multiplication by an upper-triangular matrix does not change the cusp symbol. -/
theorem cuspSym_mul_B {f : UpperHalfPlane → ℂ} (hf : Global (2 : ℤ) f) (q : ℚ) {a d : ℚ} (h : 0 < a * d)
    (b : ℚ) : eConst (Bmat 1 q 1 * qsl ModularGroup.S * Bmat a b d) f = cuspSym q f := by
  have hpos : 0 < (Bmat 1 q 1 * qsl ModularGroup.S).det.val := by
    rw [det_mul_qsl]
    exact pos_B (by norm_num) q
  rw [hf.eConst_mul hpos, (hf.slash _).eConst_B h b, zero_add]
  rfl

/-- γ = U(a/m) · S · B(m, d, 1/m) for γ = [[a, b], [m, d]] with m ≠ 0. -/
theorem qsl_eq_cusp_mul_B (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hm : γ 1 0 ≠ 0) :
    qsl γ = Bmat 1 ((γ 0 0 : ℚ) / (γ 1 0 : ℚ)) 1 * qsl ModularGroup.S *
      Bmat (γ 1 0 : ℚ) (γ 1 1 : ℚ) (1 / (γ 1 0 : ℚ)) := by
  have hmQ : ((γ 1 0 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hm
  have hd : 0 < ((γ 1 0 : ℤ) : ℚ) * (1 / ((γ 1 0 : ℤ) : ℚ)) := by
    rw [mul_one_div_cancel hmQ]
    exact one_pos
  have hdet : ((γ 0 0 : ℤ) : ℚ) * ((γ 1 1 : ℤ) : ℚ) - ((γ 0 1 : ℤ) : ℚ) * ((γ 1 0 : ℤ) : ℚ) = 1 := by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have s00 : ((ModularGroup.S 0 0 : ℤ) : ℚ) = 0 := by simp [ModularGroup.S]
  have s01 : ((ModularGroup.S 0 1 : ℤ) : ℚ) = -1 := by simp [ModularGroup.S]
  have s10 : ((ModularGroup.S 1 0 : ℤ) : ℚ) = 1 := by simp [ModularGroup.S]
  have s11 : ((ModularGroup.S 1 1 : ℤ) : ℚ) = 0 := by simp [ModularGroup.S]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_qsl γ, val_qsl ModularGroup.S,
    val_B (by norm_num : (0 : ℚ) < 1 * 1) _, val_B hd _, s00, s01, s10, s11,
    Matrix.mul_fin_two, Matrix.mul_fin_two]
  refine congr_two ?_ ?_ ?_ ?_
  · first
      | (field_simp; ring)
      | field_simp
  · first
      | (field_simp; linear_combination (-((γ 1 0 : ℤ) : ℚ)) * hdet)
      | (field_simp; linear_combination ((γ 1 0 : ℤ) : ℚ) * hdet)
      | (field_simp; linear_combination (-1 : ℚ) * hdet)
      | (field_simp; linear_combination hdet)
  · ring
  · ring

/-- A modular symbol whose matrix has lower-left entry m ≠ 0 is the cusp symbol at a/m. -/
theorem symbol_eq_cuspSym {f : UpperHalfPlane → ℂ} (hf : Global (2 : ℤ) f)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hm : γ 1 0 ≠ 0) :
    symbol γ f = cuspSym ((γ 0 0 : ℚ) / (γ 1 0 : ℚ)) f := by
  have hmQ : ((γ 1 0 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hm
  have hd : 0 < ((γ 1 0 : ℤ) : ℚ) * (1 / ((γ 1 0 : ℤ) : ℚ)) := by
    rw [mul_one_div_cancel hmQ]
    exact one_pos
  show eConst (qsl γ) f = _
  rw [qsl_eq_cusp_mul_B γ hm]
  exact cuspSym_mul_B hf _ hd _

/-- Every rational number is the first column of a matrix of SL₂(ℤ). -/
theorem exists_sl2_of_rat (q : ℚ) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, γ 0 0 = q.num ∧ γ 1 0 = (q.den : ℤ) := by
  have hc : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    show Nat.gcd q.num.natAbs ((q.den : ℤ)).natAbs = 1
    rw [Int.natAbs_natCast]
    exact q.reduced
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨⟨!![q.num, -v; (q.den : ℤ), u], ?_⟩, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination huv
  · first
      | rfl
      | simp
  · first
      | rfl
      | simp

/-- EVERY CUSP SYMBOL IS A MODULAR SYMBOL. -/
theorem cuspSym_is_symbol {f : UpperHalfPlane → ℂ} (hf : Global (2 : ℤ) f) (q : ℚ) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, cuspSym q f = symbol γ f := by
  obtain ⟨γ, h0, h1⟩ := exists_sl2_of_rat q
  have hm : γ 1 0 ≠ 0 := by
    rw [h1]
    exact_mod_cast q.den_nz
  have e : ((q.num : ℤ) : ℚ) / (((q.den : ℕ) : ℤ) : ℚ) = q := by
    rw [Int.cast_natCast]
    exact Rat.num_div_den q
  refine ⟨γ, ?_⟩
  rw [symbol_eq_cuspSym hf γ hm, h0, h1, e]

end FullBSDQ.LCCusp

#print axioms FullBSDQ.LCCusp.symbol_eq_cuspSym
#print axioms FullBSDQ.LCCusp.cuspSym_is_symbol
