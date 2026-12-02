
/- /kbk process r2: THE FAMILY TARGET on the main session's own file, with the gap restricted to the provable
class (n ≡ 5 mod 8, root number -1). Infinitude via Dirichlet is a real proof; per-n work routed through
weakBSD_of_kernel_cert. OPEN only at En_kernel_gap5 (kernel facts per n) and the rank hypothesis. -/
def famP : Set ℕ := {n | n.Prime ∧ n % 8 = 5}

theorem famP_infinite : famP.Infinite := by
  refine Set.infinite_iff_exists_gt.mpr (fun N => ?_)
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 8) (a := 5) (by decide) N
  refine ⟨p, ⟨hp, ?_⟩, hgt⟩
  have := congrArg ZMod.val hmod
  rwa [ZMod.val_natCast] at this

/-- THE GAP, corrected: kernel facts for E_n, n prime ≡ 5 mod 8 (ε = -1 class). -/
theorem En_kernel_gap5 (W : WeierstrassCurve ℚ) (n : ℕ) (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩)
    (hn : n ∈ famP) (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ) (K : ℕ) (lo T : ℝ),
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ Gr 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s) ∧
      (∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2) ∧
      lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) ∧
      (∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T) ∧ T < lo := by
  obtain ⟨hp, h8⟩ := hn
  have hsq : Squarefree n := hp.squarefree
  have h4 : n % 4 = 1 := by omega
  sorry

/-- **THE FAMILY TARGET (rank-one branch)**: infinitely many primes n ≡ 5 mod 8, and every E_n with rank 1
    satisfies weak BSD. OPEN only at En_kernel_gap5. -/
theorem congruent_family_weakBSD_5mod8 : famP.Infinite ∧
    ∀ n ∈ famP, ∀ W : WeierstrassCurve ℚ, W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ →
      Module.finrank ℤ W.toAffine.Point = 1 → WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  refine ⟨famP_infinite, fun n hn W hW hrank => ?_⟩
  obtain ⟨Fr, M, κ, c, d, Gr, K, lo, T, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch, ha, hhead, htail,
    hlt⟩ := En_kernel_gap5 W n hW hn hrank
  exact weakBSD_of_kernel_cert W Fr M κ c hM hκ hc Gr hcont hFE hd hdec hser hGr hGr1 hmatch ha K lo T hhead htail hlt
    hrank

#print axioms famP_infinite
#print axioms congruent_family_weakBSD_5mod8
