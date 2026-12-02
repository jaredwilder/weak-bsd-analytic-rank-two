
/- /solve#3 step 13: THE FROZEN TARGET at the analytic seam: weak BSD for the congruent curve y² = x³ - n²x,
n prime ≡ 5 mod 8, rank 1, from the family kernel FE (F side CLEAN, G side = famG_odd/famG_even) + the Mellin
match of the kernel to the curve's L-series + a nonzero log-moment. -/
theorem En_weakBSD_from_kernel (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W : WeierstrassCurve ℚ)
    (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  -- the ε = -1 self-dual kernel FE for this n (OPEN only at famG_odd / famG_even)
  have hFE : ∀ x : ℝ, 0 < x → blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) :=
    fun x hx => fam_kernel_FE_v3 n hn hx
  -- GAP: Mellin(blockF)·G = W.LSeries (q-series coefficients = W.LFunction via famF_closed_clean + coefficient
  -- match), the log-moment certificate, then weakBSD_of_order_one.
  sorry

#print axioms En_weakBSD_from_kernel
