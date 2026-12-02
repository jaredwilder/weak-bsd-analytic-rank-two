
/- /solve#3 step 9: famF_closed ASSEMBLY. Real proof: every block of famS has residues in [0, 4n), so each fiber
tsum becomes a sum over actual lattice points (block_fiber_tsum), and each nonempty block carries weight
χ_n(m/2) (famW_residue). OPEN only at the disjoint-union step (blocks → global normalized fiber). -/
theorem famS_range (n : ℕ) (i : ℤ × ℤ) (hi : i ∈ famS n) :
    (0 ≤ i.1 ∧ i.1 < ((4 * n : ℕ) : ℤ)) ∧ (0 ≤ i.2 ∧ i.2 < ((4 * n : ℕ) : ℤ)) := by
  unfold famS at hi
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hi
  obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, _⟩ := hi
  refine ⟨⟨a, by exact_mod_cast b⟩, ⟨c, by exact_mod_cast d⟩⟩

theorem cFof_blocks (n : ℕ) (hn : 0 < n) (m : ℕ) :
    cFof (famS n) (famW n) (4 * n) m =
      ∑ i ∈ famS n, (famW n i : ℂ) * ∑' p : blockFiber (4 * n) i m, ((((p.1.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ) := by
  unfold cFof
  refine Finset.sum_congr rfl (fun i hi => ?_)
  obtain ⟨h1, h2⟩ := famS_range n i hi
  rw [block_fiber_tsum (4 * n) (by omega) i h1 h2 m]

/-- a point of a block's fiber pins the block's weight to χ_n of the point's norm. -/
theorem famW_of_fiber (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) (m : ℕ)
    (p : blockFiber (4 * n) i m) (hpn : normdN p.1.1 p.1.2) :
    famW n i = jacobiSym (p.1.1 ^ 2 + p.1.2 ^ 2) n := by
  obtain ⟨hp1, hp2, _⟩ := p.2
  have := famW_residue n hn p.1.1 p.1.2 hpn
  rw [hp1, hp2] at this
  simpa using this

/-- GAP (disjoint union): the blocks' fibers, weighted, assemble into famH n m. -/
theorem famF_closed_even (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 0) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  rw [cFof_blocks n hn.1.pos m]
  sorry

/-- **famF_closed**, all m: odd CLEAN (famF_closed_odd), even routed through cFof_blocks. -/
theorem famF_closed' (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact famF_closed_even n hn m h
  · exact famF_closed_odd n m h

#print axioms cFof_blocks
#print axioms famW_of_fiber
#print axioms famF_closed'
