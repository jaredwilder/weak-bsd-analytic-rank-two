
/- /solve#3 step 14: gTerm_odd_zero attacked by the (2n,2n) residue-shift involution (Finset.sum_involution).
PROVED: the shift maps famS to famS, is an involution, has no fixed point, and fixes the weights. OPEN only at the
phase identity: the shift multiplies each block's phase by e^{πi(j+k)} = -1. -/
def shiftN (n : ℕ) (i : ℤ × ℤ) : ℤ × ℤ :=
  ((i.1 + 2 * n) % ((4 * n : ℕ) : ℤ), (i.2 + 2 * n) % ((4 * n : ℕ) : ℤ))

theorem famS_range' (n : ℕ) (i : ℤ × ℤ) (hi : i ∈ famS n) :
    i.1 % ((4 * n : ℕ) : ℤ) = i.1 ∧ i.2 % ((4 * n : ℕ) : ℤ) = i.2 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := famS_range n i hi
  exact ⟨Int.emod_eq_of_lt a b, Int.emod_eq_of_lt c d⟩

theorem normdN_shift (n : ℕ) (X Y : ℤ) (h : normdN X Y) : normdN (X + 2 * n) (Y + 2 * n) := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨by omega, by omega, by omega⟩

theorem shiftN_mem (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) : shiftN n i ∈ famS n := by
  have hin : normdN i.1 i.2 := by unfold famS at hi; rw [Finset.mem_filter] at hi; exact hi.2
  unfold famS shiftN
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
  have hN : (0 : ℤ) < ((4 * n : ℕ) : ℤ) := by exact_mod_cast (show 0 < 4 * n by omega)
  exact ⟨⟨⟨Int.emod_nonneg _ hN.ne', by exact_mod_cast Int.emod_lt_of_pos _ hN⟩,
    ⟨Int.emod_nonneg _ hN.ne', by exact_mod_cast Int.emod_lt_of_pos _ hN⟩⟩,
    normdN_mod n hn _ _ (normdN_shift n i.1 i.2 hin)⟩

theorem shiftN_invol (n : ℕ) (i : ℤ × ℤ) (hi : i ∈ famS n) : shiftN n (shiftN n i) = i := by
  obtain ⟨h1, h2⟩ := famS_range' n i hi
  unfold shiftN
  ext
  · show ((i.1 + 2 * n) % ((4 * n : ℕ) : ℤ) + 2 * n) % ((4 * n : ℕ) : ℤ) = i.1
    rw [Int.emod_add_emod, show i.1 + 2 * (n : ℤ) + 2 * n = i.1 + ((4 * n : ℕ) : ℤ) * 1 by push_cast; ring,
      Int.add_mul_emod_self_left, h1]
  · show ((i.2 + 2 * n) % ((4 * n : ℕ) : ℤ) + 2 * n) % ((4 * n : ℕ) : ℤ) = i.2
    rw [Int.emod_add_emod, show i.2 + 2 * (n : ℤ) + 2 * n = i.2 + ((4 * n : ℕ) : ℤ) * 1 by push_cast; ring,
      Int.add_mul_emod_self_left, h2]

theorem shiftN_ne (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) : shiftN n i ≠ i := by
  obtain ⟨h1, _⟩ := famS_range' n i hi
  obtain ⟨⟨a, b⟩, _⟩ := famS_range n i hi
  intro h
  have h' := congrArg Prod.fst h
  simp only [shiftN] at h'
  have hN : ((4 * n : ℕ) : ℤ) = 4 * n := by push_cast; ring
  rw [hN] at h' b
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rcases lt_or_ge (i.1 + 2 * n) (4 * n) with hl | hl
  · rw [Int.emod_eq_of_lt (by omega) hl] at h'; omega
  · have e : i.1 + 2 * (n : ℤ) = (i.1 + 2 * n - 4 * n) + 4 * n * 1 := by ring
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at h'
    omega

theorem famW_shift (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) : famW n (shiftN n i) = famW n i := by
  have hin : normdN i.1 i.2 := by unfold famS at hi; rw [Finset.mem_filter] at hi; exact hi.2
  obtain ⟨h1, h2⟩ := famS_range' n i hi
  have hA := famW_residue n hn (i.1 + 2 * n) (i.2 + 2 * n) (normdN_shift n i.1 i.2 hin)
  have hB := famW_residue n hn i.1 i.2 hin
  rw [h1, h2] at hB
  unfold shiftN
  rw [hA, hB, jacobiSym.mod_left, jacobiSym.mod_left (i.1 ^ 2 + i.2 ^ 2)]
  congr 1
  have : (i.1 + 2 * n) ^ 2 + (i.2 + 2 * n) ^ 2 = (i.1 ^ 2 + i.2 ^ 2) + (n : ℤ) * (4 * i.1 + 4 * i.2 + 8 * n) := by ring
  rw [this, Int.add_mul_emod_self_left]

/-- GAP (phase): the shift flips each block's phase term when j + k is odd. -/
theorem gphase_shift (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) (jk : ℤ × ℤ) (hodd : (jk.1 + jk.2) % 2 = 1) :
    (Complex.exp (2 * Real.pi * Complex.I * (((shiftN n i).2 : ℝ) / (4 * n : ℕ)) * jk.1) *
      (-Complex.I * jk.2 * Complex.exp (2 * Real.pi * Complex.I * (((shiftN n i).1 : ℝ) / (4 * n : ℕ)) * jk.2))) =
    -(Complex.exp (2 * Real.pi * Complex.I * ((i.2 : ℝ) / (4 * n : ℕ)) * jk.1) *
      (-Complex.I * jk.2 * Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℝ) / (4 * n : ℕ)) * jk.2))) := by
  sorry

/-- gTerm_odd_zero via the shift involution; OPEN only at gphase_shift. -/
theorem gTerm_odd_zero' (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (jk : ℤ × ℤ) (hodd : (jk.1 + jk.2) % 2 = 1) :
    gTerm (famS n) (famW n) (4 * n) jk = 0 := by
  have hn0 := hn.1.pos
  unfold gTerm
  refine Finset.sum_involution (fun i _ => shiftN n i) (fun i hi => ?_) (fun i hi _ => shiftN_ne n hn0 i hi)
    (fun i hi => shiftN_mem n hn0 i hi) (fun i hi => shiftN_invol n i hi)
  rw [famW_shift n hn0 i hi, gphase_shift n hn0 i hi jk hodd]
  ring

#print axioms famW_shift
#print axioms gTerm_odd_zero'
