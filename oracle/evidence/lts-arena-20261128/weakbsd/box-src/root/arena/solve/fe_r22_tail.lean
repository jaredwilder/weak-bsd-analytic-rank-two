
/- /solve#3 step 10: famF_closed_even, WEIGHT FACTORING proved: every block weight times its fiber sum equals
χ_n(m/2) times the fiber sum (empty fiber: both 0; nonempty: the point pins the weight). OPEN only at the merge
Σ_i (fiber sum of block i) = hcQ(m/2)/N. -/
theorem normdN_of_residue (n : ℕ) (X Y : ℤ) (i : ℤ × ℤ) (hi : normdN i.1 i.2)
    (h1 : X % ((4 * n : ℕ) : ℤ) = i.1) (h2 : Y % ((4 * n : ℕ) : ℤ) = i.2) : normdN X Y := by
  obtain ⟨a, b, c⟩ := hi
  have hd : ((4 : ℤ)) ∣ ((4 * n : ℕ) : ℤ) := ⟨n, by push_cast; ring⟩
  have e2 : ∀ Z : ℤ, Z % ((4 * n : ℕ) : ℤ) % 2 = Z % 2 := fun Z =>
    Int.emod_emod_of_dvd Z (dvd_trans ⟨2, by norm_num⟩ hd)
  have e4 : ∀ Z : ℤ, Z % ((4 * n : ℕ) : ℤ) % 4 = Z % 4 := fun Z => Int.emod_emod_of_dvd Z hd
  refine ⟨?_, ?_, ?_⟩
  · rw [← e2 X, h1]; exact a
  · rw [← e2 Y, h2]; exact b
  · rw [Int.add_emod, ← e4 X, ← e4 Y, h1, h2, ← Int.add_emod]; exact c

theorem weight_factor (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) (m : ℕ) (hm : m % 2 = 0) :
    (famW n i : ℂ) * ∑' p : blockFiber (4 * n) i m, ((((p.1.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ) =
      (jacobiSym ((m / 2 : ℕ) : ℤ) n : ℂ) *
        ∑' p : blockFiber (4 * n) i m, ((((p.1.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ) := by
  by_cases hE : IsEmpty (blockFiber (4 * n) i m)
  · rw [tsum_empty, mul_zero, mul_zero]
  · rw [not_isEmpty_iff] at hE
    obtain ⟨p⟩ := hE
    have hin : normdN i.1 i.2 := by
      unfold famS at hi; rw [Finset.mem_filter] at hi; exact hi.2
    obtain ⟨hp1, hp2, hp3⟩ := p.2
    have hpn := normdN_of_residue n p.1.1 p.1.2 i hin hp1 hp2
    have hw := famW_of_fiber n hn i hi m p hpn
    have hk : p.1.1 ^ 2 + p.1.2 ^ 2 = ((m / 2 : ℕ) : ℤ) := by
      have : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by push_cast; omega
      omega
    rw [hw, hk]

/-- famF_closed_even, weights factored: OPEN only at the fiber merge. -/
theorem famF_closed_even' (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 0) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  rw [cFof_blocks n hn.1.pos m]
  rw [Finset.sum_congr rfl (fun i hi => weight_factor n hn.1.pos i hi m hm), ← Finset.mul_sum]
  unfold famH
  rw [if_pos hm]
  -- MERGE GAP: Σ_{i∈famS} Σ'_{blockFiber i} X/N = hcQ(m/2)/N (disjoint union of residue classes = normalized fiber)
  sorry

#print axioms weight_factor
#print axioms famF_closed_even'
