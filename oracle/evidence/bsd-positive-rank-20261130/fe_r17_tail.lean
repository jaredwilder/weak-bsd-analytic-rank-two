
/- /kbk process r17: famF_closed at ODD m, proved: every F-side exponent qF = 2(X²+Y²) is even, so the odd-m
fibers are empty and cFof m = 0 = famH n m. Plus the both-sides-vanish half of famG at odd m reduced to fibers. -/
theorem qF_even (N : ℕ) (p q : ℤ) (mn : ℤ × ℤ) : qF N p q mn % 2 = 0 := by
  unfold qF
  have h0 : (0 : ℤ) ≤ 2 * ((N * mn.2 + q) ^ 2 + (N * mn.1 + p) ^ 2) := by positivity
  have h : ((2 * ((N * mn.2 + q) ^ 2 + (N * mn.1 + p) ^ 2)).toNat : ℤ) = 2 * ((N * mn.2 + q) ^ 2 + (N * mn.1 + p) ^ 2) :=
    Int.toNat_of_nonneg h0
  omega

theorem cFof_odd (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (m : ℕ) (hm : m % 2 = 1) :
    cFof S w N m = 0 := by
  unfold cFof
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hE : IsEmpty (qF N i.2 i.1 ⁻¹' {m}) := by
    refine ⟨fun r => ?_⟩
    have h1 : qF N i.2 i.1 r.1 = m := r.2
    have h2 := qF_even N i.2 i.1 r.1
    omega
  rw [tsum_empty, mul_zero]

theorem famF_closed_odd (n : ℕ) (m : ℕ) (hm : m % 2 = 1) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  rw [cFof_odd _ _ _ m hm]
  unfold famH
  rw [if_neg (by omega)]

#print axioms famF_closed_odd
