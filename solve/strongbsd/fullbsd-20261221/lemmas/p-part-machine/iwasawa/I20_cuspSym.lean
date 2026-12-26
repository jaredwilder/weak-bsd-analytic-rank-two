-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Integral

open UpperHalfPlane ModularForm Matrix
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym

open OAI.NumberTheory.Transcendence.MixedTate.Modular

/-- the cusp q reached inside G: Bmat 1 q 1 * S sends i-infinity to q. -/
noncomputable def cuspMat (q : ℚ) : G := Bmat 1 q 1 * qsl ModularGroup.S

noncomputable def cuspSym (q : ℚ) (f : ℍ → ℂ) : ℂ := eConst (cuspMat q) f

theorem pos_one (q : ℚ) : 0 < (Bmat (1 : ℚ) q 1).det.val := pos_B (by norm_num) q

theorem Bmat_one_zero : Bmat (1 : ℚ) 0 1 = 1 := by
  apply Units.ext
  rw [val_B (by norm_num : (0 : ℚ) < 1 * 1)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem cuspSym_zero (f : ℍ → ℂ) : cuspSym 0 f = symbol ModularGroup.S f := by
  rw [cuspSym, cuspMat, Bmat_one_zero, one_mul, eConst_symbol]

theorem cuspSym_eq_symbol_S_slash {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) (q : ℚ) :
    cuspSym q f = symbol ModularGroup.S (f ∣[(2 : ℤ)] Bmat 1 q 1) := by
  rw [cuspSym, cuspMat, hf.eConst_mul (pos_one q), hf.eConst_B (by norm_num : (0 : ℚ) < 1 * 1) q,
    add_zero, eConst_symbol]

theorem Bmat_add (q n : ℚ) : Bmat (1 : ℚ) (q + n) 1 = Bmat 1 n 1 * Bmat 1 q 1 := by
  apply Units.ext
  rw [Units.val_mul, val_B (by norm_num : (0 : ℚ) < 1 * 1), val_B (by norm_num : (0 : ℚ) < 1 * 1),
    val_B (by norm_num : (0 : ℚ) < 1 * 1)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- period-1 invariance: the cusp symbol only sees q mod 1. -/
theorem cuspSym_add_int {f : ℍ → ℂ} (hf : Global (2 : ℤ) f)
    (hper : ∀ n : ℤ, f ∣[(2 : ℤ)] Bmat 1 (n : ℚ) 1 = f) (q : ℚ) (n : ℤ) :
    cuspSym (q + n) f = cuspSym q f := by
  rw [cuspSym, cuspMat, Bmat_add, mul_assoc, hf.eConst_mul (pos_one _), hper n,
    hf.eConst_B (by norm_num : (0 : ℚ) < 1 * 1) _, add_zero]
  rfl

/-- the general Hecke-term lemma: if U * cuspMat q = cuspMat q' * V with U, V upper-triangular in G,
then the U-slashed symbol at q is the plain symbol at q'. -/
theorem cuspSym_slash_of_identity {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) {a b d a' b' d' : ℚ}
    (hU : 0 < a * d) (hV : 0 < a' * d') (q q' : ℚ)
    (hid : Bmat a b d * cuspMat q = cuspMat q' * Bmat a' b' d') :
    eConst (cuspMat q) (f ∣[(2 : ℤ)] Bmat a b d) = cuspSym q' f := by
  have e1 := hf.eConst_mul (pos_B hU b) (cuspMat q)
  rw [hid, hf.eConst_B hU b, add_zero] at e1
  have hq' : 0 < (cuspMat q').det.val := by
    rw [cuspMat, map_mul]; exact mul_pos (pos_one q') (pos_qsl _)
  rw [← e1, hf.eConst_mul hq', (hf.slash (cuspMat q')).eConst_B hV b', zero_add]
  rfl

end OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.cuspSym_zero
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.cuspSym_eq_symbol_S_slash
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.cuspSym_add_int
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.cuspSym_slash_of_identity
