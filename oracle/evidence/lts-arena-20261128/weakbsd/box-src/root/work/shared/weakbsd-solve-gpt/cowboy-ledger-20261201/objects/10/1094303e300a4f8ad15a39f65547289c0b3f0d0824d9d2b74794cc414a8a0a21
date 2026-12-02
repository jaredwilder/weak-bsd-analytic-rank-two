
/-! 36a1 normalization identity: lattice sum over x ≡ 1 mod 3, x + y odd, grouped by norm x^2 + 3y^2. -/

def c36 (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)).sum (fun ab => ab.1)

noncomputable def GnormC36 (s : ℂ) : ℂ := 6 * Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) * (Complex.Gamma s)⁻¹

def NormC (x y : ℤ) : Prop := x % 3 = 1 ∧ (x + y) % 2 = 1

instance (x y : ℤ) : Decidable (NormC x y) := by unfold NormC; infer_instance

def c36S (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)

lemma c36_def (n : ℕ) : c36 n = (c36S n).sum (fun ab => ab.1) := rfl

lemma c36_bnd {a n : ℤ} (h : a ^ 2 ≤ n) : -n ≤ a ∧ a ≤ n := by
  constructor
  · rcases le_or_gt 0 a with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ -a) (by omega : (0:ℤ) ≤ -a - 1)]
  · rcases le_or_gt a 0 with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ a) (by omega : (0:ℤ) ≤ a - 1)]

lemma mem_c36S (n : ℕ) (ab : ℤ × ℤ) :
    ab ∈ c36S n ↔ ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ NormC ab.1 ab.2 := by
  unfold c36S NormC
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h, hn⟩
    have h1 := c36_bnd (a := ab.1) (n := (n : ℤ)) (by nlinarith [sq_nonneg ab.2])
    have h2 := c36_bnd (a := ab.2) (n := (n : ℤ)) (by nlinarith [sq_nonneg ab.1])
    exact ⟨⟨h1, h2⟩, h, hn⟩

lemma c36_zero : c36 0 = 0 := by decide

noncomputable def latC (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if NormC ab.1 ab.2 then (ab.1 : ℂ) / (((ab.1 ^ 2 + 3 * ab.2 ^ 2 : ℤ) : ℂ)) ^ s else 0

def latNC (ab : ℤ × ℤ) : ℕ := (ab.1 ^ 2 + 3 * ab.2 ^ 2).toNat

lemma latNC_eq {ab : ℤ × ℤ} {n : ℕ} : latNC ab = n ↔ ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) := by
  unfold latNC
  have h0 : 0 ≤ ab.1 ^ 2 + 3 * ab.2 ^ 2 := by positivity
  generalize ab.1 ^ 2 + 3 * ab.2 ^ 2 = t at *
  omega

theorem c36_fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latNC ⁻¹' {n} : Set (ℤ × ℤ)), latC s b = LSeries.term (fun m => (c36 m : ℂ)) s n := by
  rw [tsum_subtype (latNC ⁻¹' {n}) (latC s)]
  rw [tsum_eq_sum (s := c36S n)]
  · have hsum : ∑ b ∈ c36S n, (latNC ⁻¹' {n}).indicator (latC s) b
        = ∑ b ∈ c36S n, (b.1 : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_c36S] at hb
      have hin : b ∈ latNC ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latNC_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold latC
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((c36 n : ℤ) : ℂ) = ∑ b ∈ c36S n, (b.1 : ℂ) := by rw [c36_def, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [← hc', c36_zero]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latNC ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold latC
      rw [if_neg]
      intro hN; apply hb; rw [mem_c36S]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latNC_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem lseries_c36_eq {s : ℂ} (hs : Summable (latC s)) :
    LSeries (fun m => (c36 m : ℂ)) s = ∑' ab, latC s ab := by
  have h := hs.hasSum.tsum_fiberwise latNC
  simp only [c36_fiber_tsum] at h
  exact h.tsum_eq

def latEmbC : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ :=
  Sum.elim (fun mn => (6 * mn.2 + 1, 2 * mn.1)) (fun mn => (6 * mn.2 + 4, 2 * mn.1 + 1))

theorem latEmbC_injective : Function.Injective latEmbC := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp [latEmbC, Prod.ext_iff] at h <;>
    first | (congr 1; ext <;> omega) | omega

theorem latC_zero_off (s : ℂ) (ab : ℤ × ℤ) (h : ab ∉ Set.range latEmbC) : latC s ab = 0 := by
  unfold latC
  rw [if_neg]
  rintro ⟨h1, h2⟩
  apply h
  obtain ⟨x, y⟩ := ab
  simp only at h1 h2
  by_cases hy : y % 2 = 0
  · exact ⟨Sum.inl (y / 2, (x - 1) / 6), by simp [latEmbC]; constructor <;> omega⟩
  · exact ⟨Sum.inr ((y - 1) / 2, (x - 4) / 6), by simp [latEmbC]; constructor <;> omega⟩

theorem latC_hasSum_of_parts (s : ℂ) {A B : ℂ}
    (hA : HasSum (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 1, 2 * mn.1)) A)
    (hB : HasSum (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 4, 2 * mn.1 + 1)) B) :
    HasSum (latC s) (A + B) := by
  have h : HasSum (Sum.elim (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 1, 2 * mn.1))
      (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 4, 2 * mn.1 + 1))) (A + B) := HasSum.sum hA hB
  rw [← latEmbC_injective.hasSum_iff (latC_zero_off s)]
  convert h using 1
  funext i
  rcases i with mn | mn <;> rfl

lemma latC_term (s : ℂ) (x y : ℤ) (hN : NormC x y) :
    latC s (x, y) = ((x : ℝ) : ℂ) / ((((x : ℝ)) ^ 2 + 3 * ((y : ℝ)) ^ 2 : ℝ) : ℂ) ^ s := by
  unfold latC; rw [if_pos hN]; push_cast; ring_nf

theorem latC_hasSum_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (latC s)
      ((mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) *
          HurwitzZeta.oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s +
        mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * t) *
          HurwitzZeta.oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s) /
        (Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  set K := Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s))
  have hK : K ≠ 0 := mul_ne_zero hΓ hc
  rw [add_div]
  refine latC_hasSum_of_parts s ?_ ?_
  · refine ((c36_lat1_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latC_term s _ _ (by unfold NormC; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]
  · refine ((c36_lat2_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latC_term s _ _ (by unfold NormC; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]

theorem C36_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    LambdaC36' s * GnormC36 s = LSeries (fun n => (c36 n : ℂ)) s := by
  have H := latC_hasSum_mellin hs
  rw [lseries_c36_eq H.summable, H.tsum_eq, LambdaC36'_eq_mellin]
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  have hps : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  unfold GnormC36
  rw [hexp, Complex.cpow_neg]
  rw [div_eq_mul_inv]; congr 1; rw [mul_inv, mul_inv, inv_inv]; ring

#print axioms C36_hB
