
/- /solve#3 step 16 /thinkbigger: crt_split (the last sorry of the family kernel FE) attacked. PROVED: the phase
splits as e(Z/4)·e(Z·b/n) with 4b = 1 - n (b ≡ 4⁻¹ mod n), e(Z·b/n) is stdAddChar, famW is χ_n of the residue,
and the two normalized mod-4 classes (1,0),(3,2) give e(k/4) + e((2j+3k)/4) = 2 i^k. OPEN only at
famS_crt_reindex: the CRT bijection famS n ≃ {(1,0),(3,2)} × (Z/n)² (pure re-indexing of a finite sum). -/
theorem stdAddChar_int (n : ℕ) [NeZero n] (m : ℤ) :
    (ZMod.stdAddChar (N := n) (m : ZMod n) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / n) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast]

theorem phase_split (n : ℕ) [Fact n.Prime] [NeZero n] (hn4 : n % 4 = 1) (X Y j k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((Y : ℝ) / (4 * n : ℕ)) * j) *
      Complex.exp (2 * Real.pi * Complex.I * ((X : ℝ) / (4 * n : ℕ)) * k) =
    Complex.exp (2 * Real.pi * Complex.I * ((Y * j + X * k : ℤ) : ℂ) / 4) *
      (ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (k : ZMod n) * (X : ZMod n) +
        (4 : ZMod n)⁻¹ * (j : ZMod n) * (Y : ZMod n)) : ℂ) := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, 4 * b = 1 - n := ⟨(1 - n) / 4, by omega⟩
  have hb' : (b : ZMod n) = (4 : ZMod n)⁻¹ := by
    have h1 : (4 : ZMod n) * b = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod n)) hb
      push_cast at this
      rw [this, ZMod.natCast_self, sub_zero]
    exact eq_inv_of_mul_eq_one_right h1
  rw [show (4 : ZMod n)⁻¹ * (k : ZMod n) * (X : ZMod n) + (4 : ZMod n)⁻¹ * (j : ZMod n) * (Y : ZMod n) =
      (((Y * j + X * k) * b : ℤ) : ZMod n) by push_cast; rw [hb']; ring, stdAddChar_int,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hbC : (b : ℂ) = (1 - n) / 4 := by
    have := congrArg (fun z : ℤ => (z : ℂ)) hb
    push_cast at this
    linear_combination this / 4
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  push_cast
  rw [hbC]
  field_simp
  ring

theorem mod4_value (j k : ℤ) (hev : (j + k) % 2 = 0) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) +
      Complex.exp (2 * Real.pi * Complex.I * ((2 * j + 3 * k : ℤ) : ℂ) / 4) = 2 * Complex.I ^ k := by
  have e1 : ∀ m : ℤ, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / 4) = Complex.I ^ m := fun m => by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / 4 = (m : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]
  rw [e1 k, e1 (2 * j + 3 * k)]
  have h : Complex.I ^ (2 * j + 3 * k) = Complex.I ^ k := by
    rw [show 2 * j + 3 * k = k + 2 * (j + k) by ring, zpow_add₀ Complex.I_ne_zero, zpow_mul,
      show Complex.I ^ (2 : ℤ) = -1 by rw [zpow_two, Complex.I_mul_I],
      Even.neg_one_zpow (Int.even_iff.mpr hev), mul_one]
  rw [h]
  ring

theorem famW_chi (n : ℕ) [Fact n.Prime] (i : ℤ × ℤ) (hi : i ∈ famS n) :
    (famW n i : ℂ) = (quadraticChar (ZMod n) ((i.1 : ZMod n) ^ 2 + (i.2 : ZMod n) ^ 2) : ℂ) := by
  have hin : normdN i.1 i.2 := by unfold famS at hi; rw [Finset.mem_filter] at hi; exact hi.2
  unfold famW
  rw [if_pos hin, ← jacobiSym.legendreSym.to_jacobiSym]
  simp only [legendreSym, Int.cast_add, Int.cast_pow]

/-- GAP (pure re-indexing): famS n ≃ {(1,0),(3,2)} × (Z/n)² by CRT; the mod-4 phase and the mod-n data split. -/
theorem famS_crt_reindex (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (j k : ℤ)
    (G : ZMod n → ZMod n → ℂ) :
    ∑ i ∈ famS n, Complex.exp (2 * Real.pi * Complex.I * ((i.2 * j + i.1 * k : ℤ) : ℂ) / 4) *
      G (i.1 : ZMod n) (i.2 : ZMod n) =
    (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) +
      Complex.exp (2 * Real.pi * Complex.I * ((2 * j + 3 * k : ℤ) : ℂ) / 4)) *
      ∑ x : ZMod n, ∑ y : ZMod n, G x y := by
  sorry

/-- **crt_split from the re-indexing** - real proof. -/
theorem crt_split_v2 (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (jk : ℤ × ℤ)
    (hev : (jk.1 + jk.2) % 2 = 0) :
    gaussT (famS n) (famW n) (4 * n) jk = 2 * Complex.I ^ jk.2 *
      ∑ x : ZMod n, ∑ y : ZMod n, (quadraticChar (ZMod n) (x ^ 2 + y ^ 2) : ℂ) *
        ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * x + (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * y) := by
  have hn4 : n % 4 = 1 := by omega
  have hpt : ∀ i ∈ famS n, (famW n i : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * ((i.2 : ℝ) / (4 * n : ℕ)) * jk.1) *
        Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℝ) / (4 * n : ℕ)) * jk.2)) =
      Complex.exp (2 * Real.pi * Complex.I * ((i.2 * jk.1 + i.1 * jk.2 : ℤ) : ℂ) / 4) *
        ((quadraticChar (ZMod n) ((i.1 : ZMod n) ^ 2 + (i.2 : ZMod n) ^ 2) : ℂ) *
          ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * (i.1 : ZMod n) +
            (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * (i.2 : ZMod n))) := by
    intro i hi
    rw [famW_chi n i hi, phase_split n hn4 i.1 i.2 jk.1 jk.2]
    ring
  unfold gaussT
  rw [Finset.sum_congr rfl hpt,
    famS_crt_reindex n hn jk.1 jk.2 (fun x y => (quadraticChar (ZMod n) (x ^ 2 + y ^ 2) : ℂ) *
      ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * x + (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * y)),
    mod4_value jk.1 jk.2 hev]

#print axioms stdAddChar_int
#print axioms phase_split
#print axioms mod4_value
#print axioms famW_chi
#print axioms crt_split_v2
