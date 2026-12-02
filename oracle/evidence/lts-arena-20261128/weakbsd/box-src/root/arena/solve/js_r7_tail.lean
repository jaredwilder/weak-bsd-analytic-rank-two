
/- /solve#3 step 17: the q-series conjunct instantiated on the curve. hcE is the peer's hc VERBATIM
(e13close.lean:5857); its two hypotheses are VERBATIM the CLEAN peer theorems En_family_coeff_sqfree
(t3_r59.lean, χJ n m = jacobiSym m n) and E32_LFunction_eq_hc (e13close.lean:12076). -/
def hcE (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

theorem hcQ_eq_hcE (k : ℕ) : hcQ k = (hcE k : ℂ) := by
  rw [hcQ_eq_sum, hcE, Int.cast_sum]
  unfold Gset
  refine Finset.sum_congr (Finset.filter_congr (fun p _ => ?_)) (fun _ _ => rfl)
  unfold normdN
  tauto

/-- **THE KERNEL q-SERIES IS THE CURVE'S L-SERIES**, every prime n ≡ 5 mod 8: for any curve W whose
coefficients are χ_n·(E32 coefficients) and E32 coefficients = hc (both CLEAN peer theorems),
blockF(2(4n)²x) = (1/4n)·Σ_{k≥1} a_W(k)·e^{-2πkx}. -/
theorem En_qseries_L (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2 * x) =
      (1 / ((4 * n : ℕ) : ℂ)) * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℂ) *
        Real.exp (-(2 * Real.pi * (k + 1) * x)) := by
  refine fam_qseries_L n hn (fun k => W.LFunction k) (fun k hk => ?_) hx
  rw [hW k hk, hE k, hcQ_eq_hcE]
  push_cast
  ring

#print axioms hcQ_eq_hcE
#print axioms En_qseries_L
