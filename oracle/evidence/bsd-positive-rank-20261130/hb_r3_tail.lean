
/- En_hB part 3: the Mellin bridge blockF ↦ (N²)^s · LamN, and THE FAMILY ANALYTIC PACKAGE: every analytic
conjunct of En_kernel_head_gap (Fr, M, κ, c, d, Gr with ContinuousOn, hFE, hdec, hser, Gr entire, Gr 1 ≠ 0,
Mellin(Fr)·Gr = LSeries on Re s > 3/2), every prime n ≡ 5 mod 8. -/
section FamHB3
open HurwitzZeta Filter Asymptotics MeasureTheory Set

theorem fam_mc_of_zero (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    MellinConvergent P.f s := by
  have h := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  unfold MellinConvergent at h ⊢
  refine h.congr_fun_ae ?_
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    simpa using (Set.countable_singleton (1 : ℝ)).ae_notMem volume
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hnull] with x hx0 hx1
  congr 1
  show P.f_modif x = P.f x
  simp only [WeakFEPair.f_modif, h0, hg, sub_zero, smul_zero, Pi.add_apply]
  rcases lt_or_gt_of_ne hx1 with h | h
  · rw [indicator_of_notMem (by simp; linarith), indicator_of_mem (by exact ⟨hx0, h⟩)]; simp
  · rw [indicator_of_mem (by exact h), indicator_of_notMem (by simp; intro _; linarith)]; simp

theorem blkKN_mc (N : ℤ) (hN : 0 < N) (r q : ℤ) (s : ℂ) : MellinConvergent (blkKN N r q) s := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  exact fam_mc_of_zero (cmFEPairS ((((q : ℝ) / N : ℝ)) : UnitAddCircle)
    ((((r : ℝ) / N : ℝ)) : UnitAddCircle) ((N : ℝ) ^ 2) ((N : ℝ) ^ 2) hN2 hN2) rfl rfl s

theorem famN_mellin_sum (n : ℕ) (hn : 0 < n) (s : ℂ) :
    mellin (fun t => ∑ i ∈ famS n, (famW n i : ℂ) * blkKN (4 * (n : ℤ)) i.1 i.2 t) s = LamN n hn s := by
  have hN : (0 : ℤ) < 4 * (n : ℤ) := by omega
  rw [LamN_eq]
  unfold mellin
  simp_rw [Finset.smul_sum]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← integral_const_mul]
    congr 1; funext t
    simp only [smul_eq_mul]; ring
  · intro i _
    have h := (blkKN_mc (4 * (n : ℤ)) hN i.1 i.2 s).const_smul (famW n i : ℂ)
    unfold MellinConvergent at h
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]; try ring

theorem blockF_scale (n : ℕ) (t : ℝ) :
    blockF (famS n) (famW n) (4 * n) ((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 * t) =
      ∑ i ∈ famS n, (famW n i : ℂ) * blkKN (4 * (n : ℤ)) i.1 i.2 t := by
  unfold blockF blkKN
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring_nf

theorem blockF_mellin (n : ℕ) (hn : 0 < n) (s : ℂ) :
    mellin (blockF (famS n) (famW n) (4 * n)) s =
      (((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s * LamN n hn s := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN4 : (0 : ℝ) < ((4 * (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  have hpos : (0 : ℝ) < (((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 := by positivity
  have h := mellin_comp_mul_left (blockF (famS n) (famW n) (4 * n)) s hpos
  simp only [blockF_scale] at h
  rw [famN_mellin_sum n hn s, smul_eq_mul] at h
  have h4 : (((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hc : (((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s * (((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ h4]; simp
  rw [h, ← mul_assoc, hc, one_mul]

/-- **THE FAMILY ANALYTIC PACKAGE** - every analytic conjunct of En_kernel_head_gap, every prime n ≡ 5 mod 8. -/
theorem En_analytic_package (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ Gr 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s) := by
  obtain ⟨Fr, M, κ, c, hM, hκ, hc, hFE, hser, key⟩ := En_real_kernel n hn W E hW hE
  have ha : 0 < c / Real.sqrt M := div_pos hc (Real.sqrt_pos.mpr hM)
  have hb : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hcont : ContinuousOn Fr (Set.Ioi 0) :=
    (continuousOn_const.mul (series_contOn _ hb _ ha)).congr (fun x hx => hser x hx)
  have hdec : (fun x => Fr x) =O[atTop] (fun x => Real.exp (-(c / Real.sqrt M) * x)) := by
    refine ((series_decay _ hb _ ha).const_mul_left κ).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hser x hx).symm
  set A : ℂ := (((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) with hA
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn.1.pos
  have hN4 : (0 : ℝ) < ((4 * (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  have hApos : (0 : ℝ) < (((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 := by positivity
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast hApos.ne'
  refine ⟨Fr, M, κ, c, c / Real.sqrt M, fun s => A ^ (-s) * GN n s, hM, hκ, hc, ha, hcont, hFE, hdec, hser,
    (differentiable_id.neg.const_cpow (Or.inl hA0)).mul (GN_differentiable n), ?_, ?_⟩
  · refine mul_ne_zero ?_ (GN_one_ne_zero n hn.1.pos)
    rw [Complex.cpow_def_of_ne_zero hA0]; exact Complex.exp_ne_zero _
  · intro s hs
    have hmel : mellin (fun x => (Fr x : ℂ)) s = mellin (blockF (famS n) (famW n) (4 * n)) s := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      simp only
      rw [key t ht]
    rw [hmel, blockF_mellin n hn.1.pos s]
    have hc1 : A ^ s * A ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ hA0]; simp
    show A ^ s * LamN n hn.1.pos s * (A ^ (-s) * GN n s) = _root_.LSeries (fun m => ((W.LFunction m : ℤ) : ℂ)) s
    calc A ^ s * LamN n hn.1.pos s * (A ^ (-s) * GN n s)
        = (A ^ s * A ^ (-s)) * (LamN n hn.1.pos s * GN n s) := by ring
      _ = _ := by rw [hc1, one_mul, En_hB n hn W E hW hE hs]

end FamHB3

#print axioms blockF_mellin
#print axioms En_analytic_package
