

/-- RANK-ONE WEAK BSD FROM A THETA KERNEL, any elliptic curve W over ℚ, with NO coefficient hypothesis (discharged
    for every curve by LFunction_abs_le_sq): kernel FE / continuity / decay / q-series in W's coefficients / Mellin
    match, one numeric head/tail certificate, rank 1 ⇒ WeakBSD W. -/
theorem weakBSD_of_kernel_cert' (W : WeierstrassCurve ℚ) (Fr : ℝ → ℝ) (M κ c : ℝ) (hM : 0 < M) (hκ : κ ≠ 0)
    (hc : 0 < c) (Gr : ℂ → ℂ)
    (hcont : ContinuousOn Fr (Set.Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x))
    {d : ℝ} (hd : 0 < d) (hdec : (fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x)))
    (hser : ∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(c / Real.sqrt M * (k + 1) * x)))
    (hGr : Differentiable ℂ Gr) (hGr1 : Gr 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s)
    (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (htail : ∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T)
    (hlt : T < lo)
    (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have ha : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := LFunction_abs_le_sq W (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  exact weakBSD_of_kernel_cert W Fr M κ c hM hκ hc Gr hcont hFE hd hdec hser hGr hGr1 hmatch ha K lo T hhead htail hlt
    hrank

#print axioms weakBSD_of_kernel_cert'
