
/- /kbk process r14: THE FAMILY KERNEL FE, fully wired: the ONLY input is the finite coefficient identity
cGof(m) = -(2N²)·cFof(m), N = 4n (numerically exact for m ≤ 400 at n = 5, 13: coef_check.py, same conventions:
odd slot X = i.1 paired with k, even slot Y = i.2 paired with j). -/
theorem fam_kernel_FE_of_coeff (n : ℕ) (hn : 0 < n)
    (hcoef : ∀ m : ℕ, cGof (famS n) (famW n) (4 * n) m =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * cFof (famS n) (famW n) (4 * n) m)
    {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  have hN : 0 < 4 * n := by omega
  refine fam_FE_of_coeff (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2)
    (cFof (famS n) (famW n) (4 * n)) (cGof (famS n) (famW n) (4 * n)) (fun y hy => ?_)
    (fun y hy => blockG_qseries (famS n) (famW n) (4 * n) hy) hcoef hx
  have h := blockF_qseries (famS n) (famW n) (4 * n) hN hy
  rw [← h]

/-- GAP C (finite, per n): the coefficient identity for the χ_n kernel - the Gauss-sum step. -/
theorem fam_coeff_identity (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * cFof (famS n) (famW n) (4 * n) m := by
  sorry

/-- **THE FAMILY KERNEL FE** for every prime n ≡ 5 mod 8. OPEN only at the finite identity fam_coeff_identity. -/
theorem fam_kernel_FE_final (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) :=
  fam_kernel_FE_of_coeff n hn.1.pos (fam_coeff_identity n hn) hx

#print axioms fam_kernel_FE_of_coeff
#print axioms fam_kernel_FE_final
