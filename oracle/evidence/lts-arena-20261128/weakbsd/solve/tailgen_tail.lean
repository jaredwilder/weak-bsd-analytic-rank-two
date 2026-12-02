

/-- THE TAIL HALF OF THE CERTIFICATE, for EVERY elliptic curve over ℚ, every rate c > 0 and every cut K:
    the absolute tail is bounded by the closed form (4/c²)·e^{-c(K+1)}/(1 − e^{-c}). -/
theorem tail_general (W : WeierstrassCurve ℚ) (c : ℝ) (hc : 0 < c) (K : ℕ) :
    ∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤
      (4 / c ^ 2) * Real.exp (-c) ^ (K + 1) * (1 - Real.exp (-c))⁻¹ := by
  intro m
  set a : ℕ → ℝ := fun k => ((W.LFunction (k + 1) : ℤ) : ℝ) with ha_def
  have ha : ∀ k : ℕ, |a k| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := LFunction_abs_le_sq W (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa [ha_def] using h'
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  calc ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t))
      ≤ ∑ j ∈ Finset.range m, (4 / c ^ 2) * r ^ (j + K + 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact w1_env a c hc ha (j + K)
    _ = (4 / c ^ 2) * r ^ (K + 1) * ∑ j ∈ Finset.range m, r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ (4 / c ^ 2) * r ^ (K + 1) * (1 - r)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun j _ => pow_nonneg hr0 j)

/-- RANK-ONE WEAK BSD WITH THE TAIL DISCHARGED: kernel facts + 2-torsion + descent + point + ONE numeric
    inequality (4/c²)e^{-c(K+1)}/(1-e^{-c}) < lo ≤ head sum ⇒ WeakBSD, any finitely generated E/ℚ. -/
theorem weakBSD_of_kernel_point_head (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point]
    (Fr : ℝ → ℝ) (M κ c : ℝ) (hM : 0 < M) (hκ : κ ≠ 0) (hc : 0 < c) (Gr : ℂ → ℂ)
    (hcont : ContinuousOn Fr (Set.Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x))
    {d : ℝ} (hd : 0 < d) (hdec : (fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x)))
    (hser : ∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(c / Real.sqrt M * (k + 1) * x)))
    (hGr : Differentiable ℂ Gr) (hGr1 : Gr 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s)
    (K : ℕ) (lo : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (hlt : (4 / c ^ 2) * Real.exp (-c) ^ (K + 1) * (1 - Real.exp (-c))⁻¹ < lo)
    (T2 : Finset W.toAffine.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hq : Nat.card (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) 2).range) ≤ 15)
    (Pt : W.toAffine.Point) (hPt : ∀ n : ℤ, n ≠ 0 → n • Pt ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_of_kernel_point W Fr M κ c hM hκ hc Gr hcont hFE hd hdec hser hGr hGr1 hmatch K lo _ hhead
    (tail_general W c hc K) hlt T2 hT ht hq Pt hPt

#print axioms tail_general
#print axioms weakBSD_of_kernel_point_head
