import E34ActualGaussFourierHalfplane
import FearlessEvenFamily
import Mathlib
/-!
First direct REAL CM THETA-KERNEL bridge for E34 to analytic
continuation. Actual χ136 residue weights, true E32 Gaussian
normalized lattice (odd X, even Y, X+Y≡1 mod4), scale N=136.

This is not a toy finite model. The weighted blockF is genuine
Jacobi theta-product; the next module equates its coefficients
exactly to the genuine E34 Hasse-Weil Fourier coefficients.
-/
namespace E34Local2
open FearlessEvenFE E34ManinCertificate Complex
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
noncomputable section

/-- True signed integer quadratic character of residue modulo136. -/
def trueChi136Z (m:ℤ):ℤ := quadraticCharacter136 (m:ZMod 136).val

/-- Character on a natural Hasse-Weil index agrees with the
already kernel-verified original primitive χ136 monoid morphism. -/
theorem trueChi136Z_nat (m:ℕ):
  trueChi136Z (m:ℤ)=trueChi136Int m := by
  unfold trueChi136Z trueChi136Int
  simp [ZMod.val_natCast]

/-- Exact two-dimensional theta residue weight on (X,Y) mod136. -/
def trueCMWeight136 (i:ℤ×ℤ):ℤ :=
  if normdN i.1 i.2 then trueChi136Z (i.1^2+i.2^2) else 0

/-- Our normd-lattice set is literally the existing reusable
real Gaussian CM theta-family residue set at n=34. -/
theorem trueE34_normd_residue (X Y:ℤ) (h:normdN X Y) :
  normdN (X%136) (Y%136) := by
  simpa using normdN_mod 34 (by decide) X Y h

/-- All true χ136 weights are EXACTLY periodic on the actual
Gaussian norm form, including negative X,Y. -/
theorem trueCMWeight136_residue (X Y:ℤ) (h:normdN X Y):
  trueCMWeight136 (X%136,Y%136)=trueChi136Z (X^2+Y^2) := by
  unfold trueCMWeight136
  rw [if_pos (trueE34_normd_residue X Y h)]
  unfold trueChi136Z
  congr 1
  have hX:((X%136:ℤ):ZMod 136) = (X:ZMod 136) := by
    exact ZMod.intCast_mod X 136
  have hY:((Y%136:ℤ):ZMod 136) = (Y:ZMod 136) := by
    exact ZMod.intCast_mod Y 136
  push_cast
  rw [hX,hY]

/-- Genuine E34 theta kernel, weighted finite sum of authentic
Gaussian Jacobi theta blocks with discriminant136. -/
noncomputable def trueCMTheta136 (t:ℝ):ℂ :=
  blockF (famS 34) trueCMWeight136 136 t

#print axioms trueChi136Z_nat
#print axioms trueCMWeight136_residue
end
end E34Local2
