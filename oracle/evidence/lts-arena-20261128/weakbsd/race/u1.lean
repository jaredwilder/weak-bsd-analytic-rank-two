import FormalConjectures.Millennium.BSD
/-! /solve#2 step 7 (/kbk rapid r1): L(E32,1) ≠ 0 by POSITIVITY of the kernel. Probe + first half. -/
open HurwitzZeta
#print WeakFEPair.f_modif

/-- the even kernel at shift 0 is strictly positive (its n = 0 term is 1). -/
theorem evenKernel_zero_pos {t : ℝ} (ht : 0 < t) : 0 < evenKernel ((0 : ℝ) : UnitAddCircle) t := by
  have h := hasSum_int_evenKernel 0 ht
  have hpos : ∀ n : ℤ, 0 ≤ Real.exp (-Real.pi * ((n : ℝ) + 0) ^ 2 * t) := fun n => (Real.exp_pos _).le
  have hle : Real.exp (-Real.pi * (((0 : ℤ) : ℝ) + 0) ^ 2 * t) ≤ evenKernel ((0 : ℝ) : UnitAddCircle) t := by
    rw [← h.tsum_eq]; exact h.summable.le_tsum 0 (fun n _ => hpos n)
  exact (Real.exp_pos _).trans_le hle
