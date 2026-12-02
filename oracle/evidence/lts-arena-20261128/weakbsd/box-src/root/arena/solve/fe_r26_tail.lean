
/- /solve#3 step 13: the family kernel FE, routed through the CLEAN famF_closed_clean; OPEN only at the G-side
Gauss sum, split by parity of m: odd m (cancellation of j²+k² odd fibers) and even m = 2k (Gauss sum of χ_n). -/
theorem famG_closed_split (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ)
    (hodd : m % 2 = 1 → cGof (famS n) (famW n) (4 * n) m = 0)
    (heven : m % 2 = 0 → cGof (famS n) (famW n) (4 * n) m =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact heven h
  · rw [hodd h]; unfold famH; rw [if_neg (by omega)]; ring

/-- GAP G-odd: odd-norm fibers cancel. -/
theorem famG_odd (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 1) :
    cGof (famS n) (famW n) (4 * n) m = 0 := by
  sorry

/-- GAP G-even: the Gauss-sum evaluation at m = 2k. -/
theorem famG_even (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 0) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m := by
  sorry

/-- **THE FAMILY KERNEL FE** (every prime n ≡ 5 mod 8): F side CLEAN; OPEN only at famG_odd / famG_even. -/
theorem fam_kernel_FE_v3 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  refine fam_kernel_FE_of_coeff n hn.1.pos (fun m => ?_) hx
  rw [famG_closed_split n hn m (famG_odd n hn m) (famG_even n hn m), famF_closed_clean n hn m]

#print axioms famG_closed_split
#print axioms fam_kernel_FE_v3
