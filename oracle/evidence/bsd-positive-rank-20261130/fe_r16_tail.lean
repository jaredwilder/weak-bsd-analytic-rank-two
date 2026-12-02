
/- /kbk process r16: fam_coeff_identity SPLIT into two one-sided closed forms against 32a's Hecke coefficient
hc(k) = Σ_{normalized X²+Y²=k} X (both numerically exact, k ≤ 150, n = 5, 13: hecke_check.py):
  F: cFof(2k) = χ_n(k)·hc(k)/N,   G: cGof(2k) = -2N·χ_n(k)·hc(k),   both 0 at odd m.
Then cGof = -(2N²)·cFof is ALGEBRA (proved here). -/
noncomputable def hcQ (k : ℕ) : ℂ :=
  ∑' p : {p : ℤ × ℤ // normdN p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = k}, ((p.1.1 : ℤ) : ℂ)

noncomputable def famH (n : ℕ) (m : ℕ) : ℂ :=
  if m % 2 = 0 then (jacobiSym ((m / 2 : ℕ) : ℤ) n : ℂ) * hcQ (m / 2) / ((4 * n : ℕ) : ℂ) else 0

/-- GAP F (closed form, F side): a regrouping of the definitions (χ_n depends only on X²+Y²). -/
theorem famF_closed (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  sorry

/-- GAP G (closed form, G side): the Gauss-sum evaluation. -/
theorem famG_closed (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m := by
  sorry

/-- fam_coeff_identity from the two closed forms (real proof). -/
theorem fam_coeff_identity_split (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) :
    cGof (famS n) (famW n) (4 * n) m =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * cFof (famS n) (famW n) (4 * n) m := by
  rw [famG_closed n hn m, famF_closed n hn m]

/-- **THE FAMILY KERNEL FE**, now OPEN only at the two closed forms famF_closed / famG_closed. -/
theorem fam_kernel_FE_split (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) :=
  fam_kernel_FE_of_coeff n hn.1.pos (fam_coeff_identity_split n hn) hx

#print axioms fam_coeff_identity_split
#print axioms fam_kernel_FE_split
