
/- /solve#3 step 14: gphase_shift PROVED (the (2n,2n) shift multiplies the phase by (-1)^j (-1)^k = -1),
so gTerm vanishes at every odd-norm lattice point, famG_odd is CLEAN, and the family kernel FE is OPEN only at
famG_even (the Gauss-sum closed form). -/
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

/-- The half-period phase law: shifting a residue by 2n mod 4n multiplies e^{2πi a j/4n} by (-1)^j. -/
theorem phase_half (n : ℕ) (hn : 0 < n) (a j : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((((a + 2 * n) % ((4 * n : ℕ) : ℤ) : ℤ) : ℝ) / (4 * n : ℕ)) * j) =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (4 * n : ℕ)) * j) * (-1 : ℂ) ^ j := by
  rw [Int.emod_def]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (4 * n : ℕ)) * j) * (-1 : ℂ) ^ j =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (4 * n : ℕ)) * j + (j : ℂ) * (Real.pi * Complex.I) +
        ((-(((a + 2 * n) / ((4 * n : ℕ) : ℤ)) * j) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]]
  congr 1
  push_cast
  field_simp
  ring

/-- PROVED (was the GAP): the shift flips each block's phase term when j + k is odd. -/
theorem gphase_shift (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) (jk : ℤ × ℤ) (hodd : (jk.1 + jk.2) % 2 = 1) :
    (Complex.exp (2 * Real.pi * Complex.I * (((shiftN n i).2 : ℝ) / (4 * n : ℕ)) * jk.1) *
      (-Complex.I * jk.2 * Complex.exp (2 * Real.pi * Complex.I * (((shiftN n i).1 : ℝ) / (4 * n : ℕ)) * jk.2))) =
    -(Complex.exp (2 * Real.pi * Complex.I * ((i.2 : ℝ) / (4 * n : ℕ)) * jk.1) *
      (-Complex.I * jk.2 * Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℝ) / (4 * n : ℕ)) * jk.2))) := by
  rw [show (shiftN n i).2 = (i.2 + 2 * n) % ((4 * n : ℕ) : ℤ) from rfl,
    show (shiftN n i).1 = (i.1 + 2 * n) % ((4 * n : ℕ) : ℤ) from rfl,
    phase_half n hn i.2 jk.1, phase_half n hn i.1 jk.2]
  have hodd' : Odd (jk.1 + jk.2) := Int.odd_iff.mpr hodd
  have hpm : (-1 : ℂ) ^ jk.1 * (-1 : ℂ) ^ jk.2 = -1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hodd'.neg_one_zpow]
  linear_combination (Complex.exp (2 * Real.pi * Complex.I * ((i.2 : ℝ) / (4 * n : ℕ)) * jk.1) *
      (-Complex.I * jk.2 * Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℝ) / (4 * n : ℕ)) * jk.2))) * hpm

/-- gTerm vanishes at every odd-norm lattice point (shift involution). -/
theorem gTerm_odd_zero' (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (jk : ℤ × ℤ) (hodd : (jk.1 + jk.2) % 2 = 1) :
    gTerm (famS n) (famW n) (4 * n) jk = 0 := by
  have hn0 := hn.1.pos
  unfold gTerm
  refine Finset.sum_involution (fun i _ => shiftN n i) (fun i hi => ?_) (fun i hi _ => shiftN_ne n hn0 i hi)
    (fun i hi => shiftN_mem n hn0 i hi) (fun i hi => shiftN_invol n i hi)
  rw [famW_shift n hn0 i hi, gphase_shift n hn0 i hi jk hodd]
  ring

/-- **famG_odd, CLEAN route**: odd-m G coefficients vanish. -/
theorem famG_odd_clean (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 1) :
    cGof (famS n) (famW n) (4 * n) m = 0 := by
  refine cGof_zero_of_pointwise _ _ _ m (fun jk hq => gTerm_odd_zero' n hn jk ?_)
  have h0 : (0 : ℤ) ≤ jk.1 ^ 2 + jk.2 ^ 2 := by positivity
  have hq' : jk.1 ^ 2 + jk.2 ^ 2 = (m : ℤ) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) hq
    simp only [qNorm] at this
    rw [Int.toNat_of_nonneg h0] at this; exact this
  have : (jk.1 ^ 2 + jk.2 ^ 2) % 2 = 1 := by rw [hq']; omega
  have e : (jk.1 + jk.2) % 2 = (jk.1 ^ 2 + jk.2 ^ 2) % 2 := by
    rw [Int.add_emod, Int.add_emod (jk.1 ^ 2), pow_two, pow_two, Int.mul_emod jk.1, Int.mul_emod jk.2]
    rcases Int.emod_two_eq_zero_or_one jk.1 with h1 | h1 <;> rcases Int.emod_two_eq_zero_or_one jk.2 with h2 | h2 <;>
      simp [h1, h2]
  rw [e]; exact this

/-- **THE FAMILY KERNEL FE v4** (every prime n ≡ 5 mod 8): F side CLEAN, G-odd CLEAN; OPEN only at famG_even. -/
theorem fam_kernel_FE_v4 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  refine fam_kernel_FE_of_coeff n hn.1.pos (fun m => ?_) hx
  rw [famG_closed_split n hn m (famG_odd_clean n hn m) (famG_even n hn m), famF_closed_clean n hn m]

#print axioms phase_half
#print axioms gphase_shift
#print axioms famG_odd_clean
#print axioms fam_kernel_FE_v4
