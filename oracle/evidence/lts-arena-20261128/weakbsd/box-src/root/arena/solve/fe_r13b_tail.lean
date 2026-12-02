
/- /kbk process r13b: F side wired, UNIFORM: blockF S w N (2N²x) = Σ' m, cFof S w N m · e^{-π m x}. -/
def qF (N : ℕ) (p q : ℤ) (mn : ℤ × ℤ) : ℕ := (2 * ((N * mn.2 + q) ^ 2 + (N * mn.1 + p) ^ 2)).toNat

noncomputable def fCoef (N : ℕ) (p q : ℤ) (mn : ℤ × ℤ) : ℂ := ((((N * mn.2 + q : ℤ) : ℝ) / N : ℝ) : ℂ)

theorem blkN_qseries (N : ℕ) (hN : 0 < N) (p q : ℤ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℕ => (∑' r : qF N p q ⁻¹' {m}, fCoef N p q r) * Real.exp (-(Real.pi * m * x)))
      (((evenKernel (((p : ℝ) / N : ℝ) : UnitAddCircle) (2 * N ^ 2 * x) *
        oddKernel (((q : ℝ) / N : ℝ) : UnitAddCircle) (2 * N ^ 2 * x) : ℝ) : ℂ)) := by
  apply lattice_regroup
  have h := Complex.ofRealCLM.hasSum (blkN_hasSum N hN p q hx)
  refine h.congr_fun ?_
  intro mn
  simp only [Complex.ofRealCLM_apply, latTerm, fCoef]
  have hq : ((qF N p q mn : ℕ) : ℝ) = 2 * (((N * mn.2 + q : ℤ) : ℝ) ^ 2 + ((N * mn.1 + p : ℤ) : ℝ) ^ 2) := by
    unfold qF
    have : (0 : ℤ) ≤ 2 * ((N * mn.2 + q) ^ 2 + (N * mn.1 + p) ^ 2) := by positivity
    rw [← Int.cast_natCast, Int.toNat_of_nonneg this]
    push_cast; ring
  rw [hq]
  push_cast
  congr 2
  ring

noncomputable def cFof (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (m : ℕ) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * ∑' r : qF N i.2 i.1 ⁻¹' {m}, fCoef N i.2 i.1 r

theorem blockF_qseries (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    blockF S w N (2 * N ^ 2 * x) = ∑' m : ℕ, cFof S w N m * Real.exp (-(Real.pi * m * x)) := by
  have hs : HasSum (fun m : ℕ => cFof S w N m * Real.exp (-(Real.pi * m * x))) (blockF S w N (2 * N ^ 2 * x)) := by
    unfold cFof blockF
    simp_rw [Finset.sum_mul]
    refine hasSum_sum (fun i _ => ?_)
    have h := (blkN_qseries N hN i.2 i.1 hx).mul_left (w i : ℂ)
    refine h.congr_fun ?_
    intro m; ring
  exact hs.tsum_eq.symm

#print axioms blockF_qseries
