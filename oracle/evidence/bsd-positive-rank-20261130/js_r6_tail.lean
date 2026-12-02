
/- /solve#3 step 17 /jspace: the NEXT conjunct of the family close (hser: the kernel's q-series IS the curve's
L-series). Frame break: no summability is needed anywhere - odd coefficients vanish (famF_closed_clean), so
the m-series is a re-indexed k-series by Function.Injective.tsum_eq (support ⊆ range), shifted by succ the
same way. Coefficient input = exactly the CLEAN peer facts: (EnQ n).LFunction k = χ_n(k)·E32.LFunction k
(En_family_coeff_sqfree) and E32.LFunction = hc (E32_LFunction_eq_hc), hc = hcQ. -/
theorem fam_qseries_L (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (L : ℕ → ℤ)
    (hcoef : ∀ k : ℕ, k ≠ 0 → (L k : ℂ) = (jacobiSym (k : ℤ) n : ℂ) * hcQ k) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2 * x) =
      (1 / ((4 * n : ℕ) : ℂ)) * ∑' k : ℕ, (L (k + 1) : ℂ) * Real.exp (-(2 * Real.pi * (k + 1) * x)) := by
  have hN : 0 < 4 * n := by have := hn.1.pos; omega
  rw [blockF_qseries _ _ _ hN hx]
  have hodd : ∀ m : ℕ, m % 2 = 1 → cFof (famS n) (famW n) (4 * n) m = 0 := by
    intro m hm
    rw [famF_closed_clean n hn m]
    unfold famH
    rw [if_neg (by omega)]
  have hzero : cFof (famS n) (famW n) (4 * n) 0 = 0 := by
    rw [famF_closed_clean n hn 0]
    unfold famH
    rw [if_pos (by norm_num)]
    simp [jacobiSym.zero_left hn.1.one_lt]
  set f : ℕ → ℂ := fun m => cFof (famS n) (famW n) (4 * n) m * Real.exp (-(Real.pi * m * x)) with hf
  have h2 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
  have hsupp2 : Function.support f ⊆ Set.range (fun k : ℕ => 2 * k) := by
    intro m hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact ⟨k, rfl⟩
    · exfalso
      apply hm
      simp only [hf]
      rw [hodd (2 * k + 1) (by omega), zero_mul]
  rw [← h2.tsum_eq hsupp2]
  have hsupps : Function.support (fun k : ℕ => f (2 * k)) ⊆ Set.range Nat.succ := by
    intro k hk
    rcases k with _ | k
    · exfalso
      apply hk
      simp only [hf, mul_zero, Nat.cast_zero]
      rw [hzero, zero_mul]
    · exact ⟨k, rfl⟩
  rw [← Nat.succ_injective.tsum_eq hsupps, ← tsum_mul_left]
  refine tsum_congr (fun k => ?_)
  simp only [hf]
  rw [famF_closed_clean n hn, show 2 * Nat.succ k = 2 * (k + 1) from rfl]
  unfold famH
  rw [if_pos (by omega), show 2 * (k + 1) / 2 = k + 1 by omega, ← hcoef (k + 1) (by omega)]
  have hn0 : ((4 * n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp

#print axioms fam_qseries_L
