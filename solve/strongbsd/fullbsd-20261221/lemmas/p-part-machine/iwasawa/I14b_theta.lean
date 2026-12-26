-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted, lean_pool_box.json stale since 12-22); fired instead through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Integral

open UpperHalfPlane ModularForm
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.MazurTate

/-- the SL2(Z) matrix (a b; m d) reaching the cusp a/m, from Bezout. -/
def cuspMat (m : ℕ) (a : (ZMod m)ˣ) : SL(2, ℤ) :=
  ⟨!![((a : ZMod m).val : ℤ), -Nat.gcdB (a : ZMod m).val m; (m : ℤ), Nat.gcdA (a : ZMod m).val m], by
    have h := Nat.gcd_eq_gcd_ab (a : ZMod m).val m
    rw [(ZMod.val_coe_unit_coprime a).gcd_eq_one] at h
    rw [Matrix.det_fin_two_of]
    push_cast at h
    linear_combination - h⟩

/-- Mazur-Tate element, plus part: theta_m = sum over units a of Re symbol(a/m) [a]. -/
noncomputable def theta (f : ℍ → ℂ) (m : ℕ) [NeZero m] : MonoidAlgebra ℝ (ZMod m)ˣ :=
  ∑ a : (ZMod m)ˣ, MonoidAlgebra.single a (symbol (cuspMat m a) f).re

theorem val_one_zmod_one : ((1 : (ZMod 1)ˣ) : ZMod 1).val = 0 := by decide

theorem cuspMat_one : cuspMat 1 1 = ModularGroup.S := by
  have hv := val_one_zmod_one
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [cuspMat, ModularGroup.S, hv, Nat.gcdA_zero_left, Nat.gcdB_zero_left] <;> simp

theorem cuspMat_one' : cuspMat 1 1 = ModularGroup.S := by
  apply Subtype.ext
  show !![(((1 : (ZMod 1)ˣ) : ZMod 1).val : ℤ), -Nat.gcdB ((1 : (ZMod 1)ˣ) : ZMod 1).val 1; ((1 : ℕ) : ℤ),
      Nat.gcdA ((1 : (ZMod 1)ˣ) : ZMod 1).val 1] = _
  rw [val_one_zmod_one, Nat.gcdA_zero_left, Nat.gcdB_zero_left]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]

/-- m = 1: theta_1 is the central symbol {inf, 0} = symbol S f, the L(f,1) symbol of the head. -/
theorem theta_one (f : ℍ → ℂ) : theta f 1 = MonoidAlgebra.single 1 (symbol ModularGroup.S f).re := by
  rw [theta, Fintype.sum_unique, show (default : (ZMod 1)ˣ) = 1 from Subsingleton.elim _ _, cuspMat_one']

end OAI.NumberTheory.Transcendence.MixedTate.Modular.MazurTate

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.MazurTate.cuspMat
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.MazurTate.theta
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.MazurTate.cuspMat_one
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.MazurTate.cuspMat_one'
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.MazurTate.theta_one
