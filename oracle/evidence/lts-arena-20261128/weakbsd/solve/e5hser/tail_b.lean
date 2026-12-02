
/-! ### the q-series: heat-kernel side of the same 18 blocks -/

noncomputable def latq (t : ℝ) (ab : ℤ × ℤ) : ℝ :=
  if Normd ab.1 ab.2 then ((chi5Z (ab.1 ^ 2 + ab.2 ^ 2) * ab.1 : ℤ) : ℝ) *
    Real.exp (-(Real.pi * (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℝ) * t)) else 0

theorem q5_fiber (t : ℝ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), latq t b = (c5 n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  rw [tsum_subtype (latN ⁻¹' {n}) (latq t)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (latq t) b
        = ∑ b ∈ hcS n, ((chi5Z (n : ℤ) * b.1 : ℤ) : ℝ) * Real.exp (-(Real.pi * n * t)) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold latq
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_mul]
    have hc' : ((c5 n : ℤ) : ℝ) = ∑ b ∈ hcS n, ((chi5Z (n : ℤ) * b.1 : ℤ) : ℝ) := by
      rw [c5, chi5, hc_def, Finset.mul_sum, Int.cast_sum]
    rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold latq
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

lemma latq_block (t : ℝ) (r q : ℤ) (m n : ℤ) :
    latq t (20 * n + r, 20 * m + q) = (W5 r q : ℝ) * (((20 * n + r : ℤ) : ℝ) *
      Real.exp (-(Real.pi * ((((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2) * t))) := by
  have hN : Normd (20 * n + r) (20 * m + q) ↔ Normd r q := by unfold Normd; omega
  have hchi : chi5Z ((20 * n + r) ^ 2 + (20 * m + q) ^ 2) = chi5Z (r ^ 2 + q ^ 2) := by
    rw [show (20 * n + r) ^ 2 + (20 * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + 20 * (20 * n ^ 2 + 2 * n * r + 20 * m ^ 2 + 2 * m * q) by ring, chi5Z_add20]
  unfold latq W5
  simp only
  by_cases h : Normd r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

noncomputable def blkQ (t : ℝ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℝ :=
  if (ab.1 % 20, ab.2 % 20) = i then latq t ab else 0

theorem latq_eq_sum (t : ℝ) (ab : ℤ × ℤ) : latq t ab = ∑ i ∈ S5, blkQ t i ab := by
  unfold blkQ
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold latq
    rw [if_neg]
    intro hN
    apply h
    rw [mem_S5]
    unfold Normd at *
    simp only
    omega

theorem blkQ_hasSum {t : ℝ} (ht : 0 < t) (i : ℤ × ℤ) (hi : i ∈ S5) :
    HasSum (blkQ t i) (20 * ((W5 i.1 i.2 : ℝ) *
      (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_S5] at hi
  obtain ⟨hr, hq, hN⟩ := hi
  simp only at hr hq hN ⊢
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (20 * mn.2 + r, 20 * mn.1 + q)
  have he : Function.Injective e := by
    intro x y h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hoff : ∀ ab ∉ Set.range e, blkQ t (r, q) ab = 0 := by
    intro ab hab
    unfold blkQ
    rw [if_neg]
    intro hrq
    apply hab
    simp only [Prod.mk.injEq] at hrq
    refine ⟨(ab.2 / 20, ab.1 / 20), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> omega
  rw [← he.hasSum_iff hoff]
  have hB := (theta_product_hasSumS ((q : ℝ) / 20) ((r : ℝ) / 20) 400 400 (by norm_num) (by norm_num) ht).mul_left
    (20 * (W5 r q : ℝ))
  rw [← mul_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkQ t (r, q) (20 * mn.2 + r, 20 * mn.1 + q) = _
  unfold blkQ
  rw [if_pos (by rw [Prod.mk.injEq]; constructor <;> omega), latq_block t r q mn.1 mn.2]
  have hx : -Real.pi * ((mn.1 : ℝ) + (q : ℝ) / 20) ^ 2 * (400 * t) +
      -Real.pi * ((mn.2 : ℝ) + (r : ℝ) / 20) ^ 2 * (400 * t) =
      -(Real.pi * ((((20 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + q : ℤ) : ℝ)) ^ 2) * t) := by
    push_cast; ring
  rw [← hx, Real.exp_add]
  push_cast
  ring

theorem latq_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (latq t) (∑ i ∈ S5, 20 * ((W5 i.1 i.2 : ℝ) *
      (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t)))) := by
  have h := hasSum_sum (fun i hi => blkQ_hasSum ht i hi)
  convert h using 1
  funext ab
  exact latq_eq_sum t ab

theorem F5_qseries (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ S5, (W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t)))
      = (1 / 20) * ∑' n : ℕ, (c5 n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  have H := latq_hasSum ht
  have h2 := H.tsum_fiberwise latN
  simp only [q5_fiber] at h2
  rw [h2.tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem F5_qseries_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (c5 n : ℝ) * Real.exp (-(Real.pi * n * t)))
      (20 * ∑ i ∈ S5, (W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t))) := by
  have H := latq_hasSum ht
  have h2 := H.tsum_fiberwise latN
  simp only [q5_fiber] at h2
  rw [Finset.mul_sum]
  exact h2

theorem F5_qseries_x (x : ℝ) (hx : 0 < x) :
    (∑ i ∈ S5, (W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) x *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) x))
      = (1 / 20) * ∑' n : ℕ, (c5 n : ℝ) * Real.exp (-(Real.pi * n * x / 400)) := by
  have h := F5_qseries (x / 400) (by positivity)
  rw [show (400 : ℝ) * (x / 400) = x by ring] at h
  rw [h]
  congr 1
  refine tsum_congr (fun n => ?_)
  congr 2
  ring

end E5L

#print axioms E5L.E5_hB
#print axioms E5L.F5_qseries
#print axioms E5L.F5_qseries_hasSum
#print axioms E5L.F5_qseries_x
