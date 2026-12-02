
/- /solve#3 step 13 kbk r1: block fibers in finite form, the residue partition, and famF_closed_even CLOSED. -/
theorem block_tsum_eq_sum (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) (m : ℕ) (hm : m % 2 = 0) :
    ∑' p : blockFiber (4 * n) i m, ((((p.1.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ) =
      ∑ p ∈ (Gset (m / 2)).filter (fun p => p.1 % ((4 * n : ℕ) : ℤ) = i.1 ∧ p.2 % ((4 * n : ℕ) : ℤ) = i.2),
        ((((p.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ) := by
  have hin : normdN i.1 i.2 := by unfold famS at hi; rw [Finset.mem_filter] at hi; exact hi.2
  let S := (Gset (m / 2)).filter (fun p => p.1 % ((4 * n : ℕ) : ℤ) = i.1 ∧ p.2 % ((4 * n : ℕ) : ℤ) = i.2)
  let e : blockFiber (4 * n) i m ≃ (S : Set (ℤ × ℤ)) := Equiv.subtypeEquivRight (fun p => by
    rw [Finset.mem_coe, Finset.mem_filter, mem_Gset]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨normdN_of_residue n p.1 p.2 i hin h1 h2, by omega⟩, h1, h2⟩
    · rintro ⟨⟨_, h3⟩, h1, h2⟩
      exact ⟨h1, h2, by omega⟩)
  rw [← e.symm.tsum_eq]
  exact Finset.tsum_subtype S (fun p => ((((p.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ))

/-- the residue classes mod 4n partition the normalized fiber. -/
theorem residue_partition (n : ℕ) (hn : 0 < n) (k : ℕ) (f : ℤ × ℤ → ℂ) :
    ∑ i ∈ famS n, ∑ p ∈ (Gset k).filter (fun p => p.1 % ((4 * n : ℕ) : ℤ) = i.1 ∧ p.2 % ((4 * n : ℕ) : ℤ) = i.2), f p =
      ∑ p ∈ Gset k, f p := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Gset k) (t := famS n)
    (g := fun p : ℤ × ℤ => (p.1 % ((4 * n : ℕ) : ℤ), p.2 % ((4 * n : ℕ) : ℤ))) (f := f) (fun p hp => by
      rw [mem_Gset] at hp
      unfold famS
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
      have hN : (0 : ℤ) < ((4 * n : ℕ) : ℤ) := by exact_mod_cast (show 0 < 4 * n by omega)
      exact ⟨⟨⟨Int.emod_nonneg _ hN.ne', by exact_mod_cast Int.emod_lt_of_pos _ hN⟩,
        ⟨Int.emod_nonneg _ hN.ne', by exact_mod_cast Int.emod_lt_of_pos _ hN⟩⟩,
        normdN_mod n hn p.1 p.2 hp.1⟩)
  rw [← hfib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl))
  ext p; simp only [Finset.mem_filter, Prod.ext_iff]

/-- **famF_closed_even, CLOSED.** -/
theorem famF_closed_even_clean (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 0) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  have hn0 := hn.1.pos
  rw [cFof_blocks n hn0 m]
  rw [Finset.sum_congr rfl (fun i hi => weight_factor n hn0 i hi m hm), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i hi => block_tsum_eq_sum n hn0 i hi m hm)]
  rw [residue_partition n hn0 (m / 2) (fun p => ((((p.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ))]
  unfold famH
  rw [if_pos hm, hcQ_eq_sum, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  push_cast; ring

theorem famF_closed_clean (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact famF_closed_even_clean n hn m h
  · exact famF_closed_odd n m h

#print axioms famF_closed_clean
