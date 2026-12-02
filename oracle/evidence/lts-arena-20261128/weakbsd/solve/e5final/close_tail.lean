

section E5Close
open HurwitzZeta

/-- race table T = worker S5 with W5 weights (in-world restatement of T_S5_seam). -/
theorem T_S5_seam_w (g : ℤ → ℤ → ℂ) :
    (T.map (fun t => (t.1 : ℂ) * g (t.2.2 : ℤ) (t.2.1 : ℤ))).sum = ∑ i ∈ E5L.S5, (E5L.W5 i.1 i.2 : ℂ) * g i.1 i.2 := by
  have hw : ∀ t ∈ T, t.1 = E5L.W5 (t.2.2 : ℤ) (t.2.1 : ℤ) := by decide
  have hs : E5L.S5 = (T.map (fun t => ((t.2.2 : ℤ), (t.2.1 : ℤ)))).toFinset := by decide
  have hnd : (T.map (fun t => ((t.2.2 : ℤ), (t.2.1 : ℤ)))).Nodup := by decide
  rw [hs, List.sum_toFinset _ hnd, List.map_map]
  refine congr_arg List.sum (List.map_congr_left fun t ht => ?_)
  simp only [Function.comp, hw t ht]

theorem chi5i_eq (n : ℤ) : chi5i n = E5L.chi5Z n := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  unfold chi5i E5L.chi5Z
  rcases h with h | h | h | h | h <;> simp [h]

theorem G5'_eq_Gk (x : ℝ) : ((G5' x : ℝ) : ℂ) = Gk x := by
  have h := T_S5_seam_w (fun r q => ((cosKernel ((((q : ℝ) / 20 : ℝ)) : UnitAddCircle) x *
    sinKernel ((((r : ℝ) / 20 : ℝ)) : UnitAddCircle) x : ℝ) : ℂ))
  try simp only at h
  unfold Gk
  rw [h]
  simp only [G5', Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]

/-- THE E_5 KERNEL FUNCTIONAL EQUATION for the worker kernel Fr5 (root number -1, level 800). -/
theorem Fr5_FE (x : ℝ) (hx : 0 < x) : Fr5 (1 / x) = -(800 * x ^ 2) * Fr5 (800 * x) := by
  set S : ℝ := ∑' n : ℕ, (E5L.c5 n : ℝ) * Real.exp (-(2 * Real.pi * n * x)) with hSdef
  have hc5 : ∀ n : ℕ, E5L.c5 n = chi5i n * hc n := by
    intro n; simp [E5L.c5, E5L.chi5, chi5i_eq]
  have hS : (∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * (Real.exp (-(2 * Real.pi * n * x)) : ℂ)) = ((S : ℝ) : ℂ) := by
    rw [hSdef, Complex.ofReal_tsum]
    congr 1; funext n; rw [hc5 n]; push_cast; ring
  have hG : ((G5' x : ℝ) : ℂ) = -40 * ((S : ℝ) : ℂ) := by
    rw [G5'_eq_Gk, Gk_qseries_final hx, ← hS]
  have hGr : G5' x = -40 * S := by exact_mod_cast hG
  have hF' : Fr5 (800 * x) = (1 / 20) * S := by
    have h := E5L.F5_qseries_x (800 * x) (by positivity)
    have e : ∀ n : ℕ, -(Real.pi * (n : ℝ) * (800 * x) / 400) = -(2 * Real.pi * n * x) := fun n => by ring
    simp only [e] at h
    unfold Fr5
    rw [h]
  rw [Fr5_inv x hx, hGr, hF']; ring

/-- WEAK BSD FOR y² = x³ - 25x (congruent number 5, rank 1). No hypotheses. -/
theorem E5_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E5Q.toAffine :=
  E5_weakBSD_of_FE Fr5_FE

end E5Close

#print axioms Fr5_FE
#print axioms E5_weakBSD
