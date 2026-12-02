import Mathlib

/-- RESCALE THE ROOT-NUMBER -1 FE, any kernel F5 and level M > 0: if F5(1/(M x)) = -(M x²) F5(x), then
    F(t) := F5(u t) with u = 1/√M satisfies F(1/x) = -x² F(x) - the normalization selfDualPair and the T_5
    certificate expect. -/
theorem fe_rescale (F5 : ℝ → ℝ) (M : ℝ) (hM : 0 < M)
    (hFE : ∀ x : ℝ, 0 < x → F5 (1 / (M * x)) = -(M * x ^ 2) * F5 x) :
    ∀ x : ℝ, 0 < x → F5 ((1 / Real.sqrt M) * (1 / x)) = -(x ^ 2) * F5 ((1 / Real.sqrt M) * x) := by
  intro x hx
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hss : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  set y := (1 / Real.sqrt M) * x with hy
  have hy0 : 0 < y := by positivity
  have h := hFE y hy0
  have e1 : 1 / (M * y) = (1 / Real.sqrt M) * (1 / x) := by
    have hMM : M = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt hM.le).symm
    calc 1 / (M * y) = 1 / (Real.sqrt M * Real.sqrt M * ((1 / Real.sqrt M) * x)) := by rw [hy, ← hMM]
      _ = (1 / Real.sqrt M) * (1 / x) := by field_simp
  have e2 : M * y ^ 2 = x ^ 2 := by
    rw [hy]; field_simp; rw [hss]
  rw [e1, e2] at h
  exact h

/-- and the Mellin transform moves by a power of the scale: mellin (F5 (u·)) s = u^{-s} mellin F5 s. -/
theorem mellin_rescale (F5 : ℝ → ℂ) (M : ℝ) (hM : 0 < M) (s : ℂ) :
    mellin (fun t => F5 ((1 / Real.sqrt M) * t)) s = (((1 / Real.sqrt M : ℝ)) : ℂ) ^ (-s) • mellin F5 s :=
  mellin_comp_mul_left F5 s (by positivity)

#print axioms fe_rescale
#print axioms mellin_rescale
