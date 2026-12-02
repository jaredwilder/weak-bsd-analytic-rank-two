
/- /kbk process r20: famF_closed ASSEMBLY, PER-BLOCK STEP: one block's fiber tsum equals the tsum over the actual
lattice points in residue class i with 2(X²+Y²) = m, of X/N. Equiv built from blockPt/blockOf (CLEAN r19). -/
def blockFiber (N : ℕ) (i : ℤ × ℤ) (m : ℕ) : Type :=
  {p : ℤ × ℤ // p.1 % (N : ℤ) = i.1 ∧ p.2 % (N : ℤ) = i.2 ∧ 2 * (p.1 ^ 2 + p.2 ^ 2) = (m : ℤ)}

noncomputable def blockEquiv (N : ℕ) (hN : 0 < N) (i : ℤ × ℤ) (h1 : 0 ≤ i.1 ∧ i.1 < N) (h2 : 0 ≤ i.2 ∧ i.2 < N)
    (m : ℕ) : (qF N i.2 i.1 ⁻¹' {m}) ≃ blockFiber N i m where
  toFun r := ⟨blockPt N i r.1, by
    have hb := blockOf_blockPt N hN i r.1 h1 h2
    have hr : qF N i.2 i.1 r.1 = m := r.2
    have hq := qF_blockPt N i r.1
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (fun z => z.1.1) hb; simpa [blockOf] using this
    · have := congrArg (fun z => z.1.2) hb; simpa [blockOf] using this
    · rw [← hq, hr]⟩
  invFun p := ⟨(blockOf N p.1).2, by
    obtain ⟨hp1, hp2, hp3⟩ := p.2
    show qF N i.2 i.1 (blockOf N p.1).2 = m
    have hq := qF_blockPt N i (blockOf N p.1).2
    have hpt : blockPt N i (blockOf N p.1).2 = p.1 := by
      have := blockPt_blockOf N p.1
      have hi : (blockOf N p.1).1 = i := by
        unfold blockOf; ext <;> simp [hp1, hp2]
      rw [hi] at this; exact this
    rw [hpt] at hq
    have : ((qF N i.2 i.1 (blockOf N p.1).2 : ℕ) : ℤ) = (m : ℤ) := by rw [hq, hp3]
    exact_mod_cast this⟩
  left_inv r := by
    apply Subtype.ext
    have hb := blockOf_blockPt N hN i r.1 h1 h2
    simp only
    rw [hb]
  right_inv p := by
    obtain ⟨hp1, hp2, hp3⟩ := p.2
    apply Subtype.ext
    simp only
    have := blockPt_blockOf N p.1
    have hi : (blockOf N p.1).1 = i := by
      unfold blockOf; ext <;> simp [hp1, hp2]
    rw [hi] at this; exact this

/-- one block's fiber sum, as a sum over actual lattice points. -/
theorem block_fiber_tsum (N : ℕ) (hN : 0 < N) (i : ℤ × ℤ) (h1 : 0 ≤ i.1 ∧ i.1 < N) (h2 : 0 ≤ i.2 ∧ i.2 < N)
    (m : ℕ) :
    ∑' r : qF N i.2 i.1 ⁻¹' {m}, fCoef N i.2 i.1 r = ∑' p : blockFiber N i m, ((((p.1.1 : ℤ) : ℝ) / N : ℝ) : ℂ) := by
  rw [← (blockEquiv N hN i h1 h2 m).tsum_eq]
  rfl

#print axioms block_fiber_tsum
