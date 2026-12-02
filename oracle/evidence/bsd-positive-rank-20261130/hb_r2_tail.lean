
/- En_hB part 2: the residue split over famS n at modulus N = 4n, the block sum, and the completed
L-function identity Lam_n · G_n = LSeries(W) on Re s > 3/2, every prime n ≡ 5 mod 8. -/
section FamHB2

theorem mem_famS (n : ℕ) (i : ℤ × ℤ) :
    i ∈ famS n ↔ (0 ≤ i.1 ∧ i.1 < 4 * (n : ℤ)) ∧ (0 ≤ i.2 ∧ i.2 < 4 * (n : ℤ)) ∧ normdN i.1 i.2 := by
  unfold famS
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, and_assoc]

noncomputable def blkFn (n : ℕ) (s : ℂ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℂ :=
  if (ab.1 % (4 * (n : ℤ)), ab.2 % (4 * (n : ℤ))) = i then latn n s ab else 0

theorem latn_eq_sum (n : ℕ) (hn : 0 < n) (s : ℂ) (ab : ℤ × ℤ) :
    latn n s ab = ∑ i ∈ famS n, blkFn n s i ab := by
  unfold blkFn
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold latn
    rw [if_neg]
    intro hN
    apply h
    have hN4 : (0 : ℤ) < 4 * (n : ℤ) := by have : (0 : ℤ) < n := by exact_mod_cast hn
                                           linarith
    have hm := normdN_mod n hn _ _ hN
    push_cast at hm
    rw [mem_famS]
    exact ⟨⟨Int.emod_nonneg _ hN4.ne', Int.emod_lt_of_pos _ hN4⟩,
      ⟨Int.emod_nonneg _ hN4.ne', Int.emod_lt_of_pos _ hN4⟩, hm⟩

theorem latn_block (n : ℕ) (s : ℂ) (r q : ℤ) (a m : ℤ) :
    latn n s (4 * (n : ℤ) * a + r, 4 * (n : ℤ) * m + q) = (famW n (r, q) : ℂ) *
      ((((4 * (n : ℤ) * a + r : ℤ) : ℝ) : ℂ) /
        (((((4 * (n : ℤ) * a + r : ℤ) : ℝ)) ^ 2 + (((4 * (n : ℤ) * m + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s) := by
  have hN : normdN (4 * (n : ℤ) * a + r) (4 * (n : ℤ) * m + q) ↔ normdN r q := by
    unfold normdN
    rw [show 4 * (n : ℤ) * a = 4 * ((n : ℤ) * a) by ring, show 4 * (n : ℤ) * m = 4 * ((n : ℤ) * m) by ring]
    generalize (n : ℤ) * a = P
    generalize (n : ℤ) * m = Q
    omega
  have hchi : jacobiSym ((4 * (n : ℤ) * a + r) ^ 2 + (4 * (n : ℤ) * m + q) ^ 2) n = jacobiSym (r ^ 2 + q ^ 2) n := by
    rw [jacobiSym.mod_left, jacobiSym.mod_left (r ^ 2 + q ^ 2)]
    congr 1
    rw [show (4 * (n : ℤ) * a + r) ^ 2 + (4 * (n : ℤ) * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + (n : ℤ) * (16 * n * a ^ 2 + 8 * a * r + 16 * n * m ^ 2 + 8 * m * q) by ring,
      Int.add_mul_emod_self_left]
  unfold latn famW
  simp only
  by_cases h : normdN r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

theorem blkFn_hasSum (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {s : ℂ} (hs : 3 / 2 < s.re) (i : ℤ × ℤ)
    (hi : i ∈ famS n) :
    HasSum (blkFn n s i) ((famW n i : ℂ) * mellin (blkKN (4 * (n : ℤ)) i.1 i.2) s /
      (Complex.Gamma s * ((1 / ((4 * (n : ℤ) : ℤ) : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_famS] at hi
  obtain ⟨hr, hq, hNd⟩ := hi
  simp only at hr hq hNd ⊢
  set N : ℤ := 4 * (n : ℤ) with hNdef
  have hN : 0 < N := by have : (0 : ℤ) < n := by exact_mod_cast hn.1.pos
                        rw [hNdef]; linarith
  have hNe : N % 2 = 0 := by rw [hNdef]; omega
  have hr2 : r % 2 = 1 := hNd.1
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : ((1 / (N : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by simpa using hNc) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  have hK : Complex.Gamma s * ((1 / (N : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := mul_ne_zero hΓ hc
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (N * mn.2 + r, N * mn.1 + q)
  have he : Function.Injective e := by
    intro x y h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hN.ne' (by linarith [h.2])) (mul_left_cancel₀ hN.ne' (by linarith [h.1]))
  have hoff : ∀ ab ∉ Set.range e, blkFn n s (r, q) ab = 0 := by
    intro ab hab
    unfold blkFn
    rw [if_neg]
    intro hrq
    apply hab
    simp only [Prod.mk.injEq] at hrq
    refine ⟨(ab.2 / N, ab.1 / N), ?_⟩
    have h1 := Int.mul_ediv_add_emod ab.1 N
    have h2 := Int.mul_ediv_add_emod ab.2 N
    refine Prod.ext ?_ ?_
    · show N * (ab.1 / N) + r = ab.1
      rw [← hrq.1]; exact h1
    · show N * (ab.2 / N) + q = ab.2
      rw [← hrq.2]; exact h2
  rw [← he.hasSum_iff hoff]
  have hB := ((blkN_mellin N hN hNe r q hr2 hs).div_const
    (Complex.Gamma s * ((1 / (N : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)))).mul_left (famW n (r, q) : ℂ)
  rw [mul_div_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkFn n s (r, q) (N * mn.2 + r, N * mn.1 + q) = _
  unfold blkFn
  have hm1 : (N * mn.2 + r) % N = r := by
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.1 hr.2]
  have hm2 : (N * mn.1 + q) % N = q := by
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hq.1 hq.2]
  rw [if_pos (by rw [hm1, hm2]), latn_block n s r q mn.2 mn.1]
  rw [← mul_assoc (Complex.Gamma s), mul_div_cancel_left₀ _ hK]

theorem latn_hasSum (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (latn n s) (∑ i ∈ famS n, (famW n i : ℂ) * mellin (blkKN (4 * (n : ℤ)) i.1 i.2) s /
      (Complex.Gamma s * ((1 / ((4 * (n : ℤ) : ℤ) : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have h := hasSum_sum (fun i hi => blkFn_hasSum n hn hs i hi)
  rw [show latn n s = fun ab => _ from funext (fun ab => latn_eq_sum n hn.1.pos s ab)]
  exact h

/-- the family completed L-function: a weighted sum of famS-many scaled CM pairs (blockLambda, E13Base). -/
noncomputable def LamN (n : ℕ) (hn : 0 < n) (s : ℂ) : ℂ :=
  blockLambda (famS n) (fun i => (famW n i : ℂ))
    (fun i => ((((i.2 : ℝ) / ((4 * (n : ℤ) : ℤ) : ℝ) : ℝ)) : UnitAddCircle))
    (fun i => ((((i.1 : ℝ) / ((4 * (n : ℤ) : ℤ) : ℝ) : ℝ)) : UnitAddCircle))
    (((4 * (n : ℤ) : ℤ) : ℝ) ^ 2) (((4 * (n : ℤ) : ℤ) : ℝ) ^ 2)
    (by have : (0 : ℝ) < ((4 * (n : ℤ) : ℤ) : ℝ) := by push_cast; positivity
        positivity)
    (by have : (0 : ℝ) < ((4 * (n : ℤ) : ℤ) : ℝ) := by push_cast; positivity
        positivity) s

theorem LamN_differentiable (n : ℕ) (hn : 0 < n) : Differentiable ℂ (LamN n hn) :=
  blockLambda_differentiable _ _ _ _ _ _ _ _

theorem LamN_eq (n : ℕ) (hn : 0 < n) (s : ℂ) :
    LamN n hn s = ∑ i ∈ famS n, (famW n i : ℂ) * mellin (blkKN (4 * (n : ℤ)) i.1 i.2) s := by
  unfold LamN blockLambda
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rfl

noncomputable def GN (n : ℕ) (s : ℂ) : ℂ := ((4 * (n : ℤ) : ℤ) : ℂ) * Gnorm (Complex.log ((Real.pi : ℝ) : ℂ)) s

theorem GN_differentiable (n : ℕ) : Differentiable ℂ (GN n) :=
  (differentiable_const _).mul (Gnorm_differentiable _)

theorem GN_one_ne_zero (n : ℕ) (hn : 0 < n) : GN n 1 ≠ 0 := by
  unfold GN
  refine mul_ne_zero ?_ (Gnorm_one_ne_zero _)
  have : (0 : ℤ) < 4 * (n : ℤ) := by have : (0 : ℤ) < n := by exact_mod_cast hn
                                     linarith
  exact_mod_cast this.ne'

/-- **En_hB, uniform in n**: the family completed L-function times an entire normalizer IS the curve's
L-series on Re s > 3/2, for every prime n ≡ 5 mod 8 (coefficient inputs = CLEAN peer theorems). -/
theorem En_hB (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) {s : ℂ} (hs : 3 / 2 < s.re) :
    LamN n hn.1.pos s * GN n s = LSeries (fun m => (W.LFunction m : ℂ)) s := by
  have H := latn_hasSum n hn hs
  rw [lseries_latn n W E hW hE H.summable, H.tsum_eq, LamN_eq, ← Finset.sum_div]
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hps : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact hq h.1
  have hN : ((4 * (n : ℤ) : ℤ) : ℂ) ≠ 0 := by
    have : (0 : ℤ) < 4 * (n : ℤ) := by have : (0 : ℤ) < n := by exact_mod_cast hn.1.pos
                                       linarith
    exact_mod_cast this.ne'
  unfold GN Gnorm
  rw [hexp, Complex.cpow_neg]
  field_simp

end FamHB2

#print axioms latn_block
#print axioms blkFn_hasSum
#print axioms LamN_eq
#print axioms En_hB
