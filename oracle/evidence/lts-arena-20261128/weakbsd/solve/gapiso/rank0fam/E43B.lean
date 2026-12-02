import E43A

open IsDedekindDomain WithZero IsDiscreteValuationRing

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 200000

open E43T

namespace E43L
open HurwitzZeta Filter Asymptotics

/-- χ20 = Kronecker symbol (172/·) = (3/·) on odd n, as a function of n mod 172. -/
def chi43Z (n : ℤ) : ℤ :=
  if n % 43 = 0 then 0 else if n % 43 = 1 ∨ n % 43 = 4 ∨ n % 43 = 6 ∨ n % 43 = 9 ∨ n % 43 = 10 ∨ n % 43 = 11 ∨ n % 43 = 13 ∨ n % 43 = 14 ∨ n % 43 = 15 ∨ n % 43 = 16 ∨ n % 43 = 17 ∨ n % 43 = 21 ∨ n % 43 = 23 ∨ n % 43 = 24 ∨ n % 43 = 25 ∨ n % 43 = 31 ∨ n % 43 = 35 ∨ n % 43 = 36 ∨ n % 43 = 38 ∨ n % 43 = 40 ∨ n % 43 = 41 then 1 else -1

def chi43 (n : ℕ) : ℤ := chi43Z (n : ℤ)

lemma chi43Z_add20 (a k : ℤ) : chi43Z (a + 172 * k) = chi43Z a := by
  unfold chi43Z; rw [show a + 172 * k = a + 43 * (4 * k) by ring, Int.add_mul_emod_self_left]

/-- block weight: residue class (r, q) of (x mod 172, y mod 172). -/
def W43 (r q : ℤ) : ℤ := if Normd r q then chi43Z (r ^ 2 + q ^ 2) else 0

/-- the twisted coefficient c43 n = χ20(n) · c32(n). -/
def c43 (n : ℕ) : ℤ := chi43 n * hc n

/-- the twisted lattice summand. -/
noncomputable def lat43 (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if Normd ab.1 ab.2 then ((chi43Z (ab.1 ^ 2 + ab.2 ^ 2) * ab.1 : ℤ) : ℂ) /
    (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℂ) ^ s else 0

lemma c43_zero : c43 0 = 0 := by simp [c43, chi43, chi43Z]

theorem c43_fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), lat43 s b = LSeries.term (fun m => (c43 m : ℂ)) s n := by
  rw [tsum_subtype (latN ⁻¹' {n}) (lat43 s)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (lat43 s) b
        = ∑ b ∈ hcS n, ((chi43Z (n : ℤ) * b.1 : ℤ) : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold lat43
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((c43 n : ℤ) : ℂ) = ∑ b ∈ hcS n, ((chi43Z (n : ℤ) * b.1 : ℤ) : ℂ) := by
      rw [c43, chi43, hc_def, Finset.mul_sum, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [← hc', c43_zero]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold lat43
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem lseries_c43_eq {s : ℂ} (hs : Summable (lat43 s)) :
    LSeries (fun m => (c43 m : ℂ)) s = ∑' ab, lat43 s ab := by
  have h := hs.hasSum.tsum_fiberwise latN
  simp only [c43_fiber_tsum] at h
  exact h.tsum_eq

/-! ### one scaled block, generic in the residue class (r, q), r odd -/

theorem blk_summable {σ : ℝ} (hσ : 3 / 2 < σ) (r q : ℤ) :
    Summable fun mn : ℤ × ℤ => |((172 * mn.2 + r : ℤ) : ℝ)| /
      ((((172 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((172 * mn.1 + q : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![172 * mn.2 + r, 172 * mn.1 + q]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

theorem blk_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / 172 : ℝ) : ℂ) / ((Real.pi * (29584 * (y / 172) ^ 2 + 29584 * (x / 172) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 172 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrw : Real.pi * (29584 * (y / 172) ^ 2 + 29584 * (x / 172) ^ 2) = Real.pi * (x ^ 2 + y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

lemma blk_norm_term (m n r q : ℤ) (hr : r % 2 = 1) {σ : ℝ} :
    ‖(((n : ℝ) + (r : ℝ) / 172 : ℝ) : ℂ)‖ /
        (Real.pi * (29584 * ((m : ℝ) + (q : ℝ) / 172) ^ 2 + 29584 * ((n : ℝ) + (r : ℝ) / 172) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / 172 *
        (|((172 * n + r : ℤ) : ℝ)| / ((((172 * n + r : ℤ) : ℝ)) ^ 2 + (((172 * m + q : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (((172 * n + r : ℤ) : ℝ)) ^ 2 + (((172 * m + q : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (29584 * ((m : ℝ) + (q : ℝ) / 172) ^ 2 + 29584 * ((n : ℝ) + (r : ℝ) / 172) ^ 2) =
      Real.pi * ((((172 * n + r : ℤ) : ℝ)) ^ 2 + (((172 * m + q : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + (r : ℝ) / 172 : ℝ) : ℂ)‖ = |((172 * n + r : ℤ) : ℝ)| / 172 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + (r : ℝ) / 172 = (172 * n + r) / 172 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((172 * n + r : ℤ) : ℝ)) ^ 2 + (((172 * m + q : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((172 * n + r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (172 * n + r : ℤ) ≠ 0 by omega)
    have : 0 < (((172 * n + r : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((172 * m + q : ℤ) : ℝ))]
  · have h2 : ((((172 * n + r : ℤ) : ℝ)) ^ 2 + (((172 * m + q : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

/-- the block kernel: evenKernel in y (shift q/172), oddKernel in x (shift r/172), both scaled by 29584. -/
noncomputable def blkK (r q : ℤ) (t : ℝ) : ℂ :=
  ((evenKernel ((((q : ℝ) / 172 : ℝ)) : UnitAddCircle) (29584 * t) *
    oddKernel ((((r : ℝ) / 172 : ℝ)) : UnitAddCircle) (29584 * t) : ℝ) : ℂ)

theorem blk_mellin (r q : ℤ) (hr : r % 2 = 1) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 172 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((172 * mn.2 + r : ℤ) : ℝ) : ℂ) /
          (((((172 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((172 * mn.1 + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (blkK r q) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + (r : ℝ) / 172 : ℝ) : ℂ)‖ /
      (Real.pi * (29584 * ((mn.1 : ℝ) + (q : ℝ) / 172) ^ 2 + 29584 * ((mn.2 : ℝ) + (r : ℝ) / 172) ^ 2)) ^ s.re := by
    have := ((blk_summable hs r q).mul_left (Real.pi ^ (-s.re) / 172))
    refine this.congr fun mn => ?_
    rw [blk_norm_term _ _ _ _ hr]
  have h := theta_product_mellinS ((q : ℝ) / 172) ((r : ℝ) / 172) 29584 29584 (by norm_num) (by norm_num)
    (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((172 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((172 * mn.1 + q : ℤ) : ℝ)) ^ 2 := by
    have : ((172 * mn.2 + r : ℤ) : ℝ) ≠ 0 := by
      have : (172 * mn.2 + r : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := blk_term_scale (((172 * mn.2 + r : ℤ) : ℝ)) (((172 * mn.1 + q : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + (r : ℝ) / 172) = ((172 * mn.2 + r : ℤ) : ℝ) / 172 := by push_cast; ring
  have e2 : Real.pi * (29584 * ((mn.1 : ℝ) + (q : ℝ) / 172) ^ 2 + 29584 * (((172 * mn.2 + r : ℤ) : ℝ) / 172) ^ 2) =
      Real.pi * (29584 * (((172 * mn.1 + q : ℤ) : ℝ) / 172) ^ 2 + 29584 * (((172 * mn.2 + r : ℤ) : ℝ) / 172) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]

/-! ### the residue-class split -/

/-- the 18 residue classes (x mod 172, y mod 172) carrying Normd (two of them have weight 0). -/
def S43 : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) 172 ×ˢ Finset.Ico (0 : ℤ) 172).filter (fun i => Normd i.1 i.2)

lemma mem_S43 {i : ℤ × ℤ} : i ∈ S43 ↔ (0 ≤ i.1 ∧ i.1 < 172) ∧ (0 ≤ i.2 ∧ i.2 < 172) ∧ Normd i.1 i.2 := by
  unfold S43
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, and_assoc]

noncomputable def blkF (s : ℂ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℂ :=
  if (ab.1 % 172, ab.2 % 172) = i then lat43 s ab else 0

theorem lat43_eq_sum (s : ℂ) (ab : ℤ × ℤ) : lat43 s ab = ∑ i ∈ S43, blkF s i ab := by
  unfold blkF
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold lat43
    rw [if_neg]
    intro hN
    apply h
    rw [mem_S43]
    unfold Normd at *
    simp only
    omega

lemma lat43_block (s : ℂ) (r q : ℤ) (hr : 0 ≤ r ∧ r < 172) (hq : 0 ≤ q ∧ q < 172) (m n : ℤ) :
    lat43 s (172 * n + r, 172 * m + q) = (W43 r q : ℂ) *
      ((((172 * n + r : ℤ) : ℝ) : ℂ) /
        (((((172 * n + r : ℤ) : ℝ)) ^ 2 + (((172 * m + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s) := by
  have hN : Normd (172 * n + r) (172 * m + q) ↔ Normd r q := by unfold Normd; omega
  have hchi : chi43Z ((172 * n + r) ^ 2 + (172 * m + q) ^ 2) = chi43Z (r ^ 2 + q ^ 2) := by
    rw [show (172 * n + r) ^ 2 + (172 * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + 172 * (172 * n ^ 2 + 2 * n * r + 172 * m ^ 2 + 2 * m * q) by ring, chi43Z_add20]
  unfold lat43 W43
  simp only
  by_cases h : Normd r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

theorem blkF_hasSum {s : ℂ} (hs : 3 / 2 < s.re) (i : ℤ × ℤ) (hi : i ∈ S43) :
    HasSum (blkF s i) ((W43 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 172 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_S43] at hi
  obtain ⟨hr, hq, hN⟩ := hi
  simp only at hr hq hN ⊢
  have hr2 : r % 2 = 1 := hN.1
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 172 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  have hK : Complex.Gamma s * ((1 / 172 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := mul_ne_zero hΓ hc
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (172 * mn.2 + r, 172 * mn.1 + q)
  have he : Function.Injective e := by
    intro x y h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hoff : ∀ ab ∉ Set.range e, blkF s (r, q) ab = 0 := by
    intro ab hab
    unfold blkF
    rw [if_neg]
    intro hrq
    apply hab
    simp only [Prod.mk.injEq] at hrq
    refine ⟨(ab.2 / 172, ab.1 / 172), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> omega
  rw [← he.hasSum_iff hoff]
  have hB := ((blk_mellin r q hr2 hs).div_const
    (Complex.Gamma s * ((1 / 172 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))).mul_left (W43 r q : ℂ)
  rw [mul_div_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkF s (r, q) (172 * mn.2 + r, 172 * mn.1 + q) = _
  unfold blkF
  rw [if_pos (by rw [Prod.mk.injEq]; constructor <;> omega), lat43_block s r q hr hq mn.1 mn.2]
  rw [← mul_assoc (Complex.Gamma s), mul_div_cancel_left₀ _ hK]

theorem lat43_hasSum {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (lat43 s) (∑ i ∈ S43, (W43 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 172 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have h := hasSum_sum (fun i hi => blkF_hasSum hs i hi)
  rw [show lat43 s = fun ab => _ from funext (fun ab => lat43_eq_sum s ab)]
  exact h

/-! ### the completed L-function: 18 weighted scaled CM pairs (blockLambda), times an entire normalizer -/

noncomputable def Lam43 (s : ℂ) : ℂ :=
  blockLambda S43 (fun i => (W43 i.1 i.2 : ℂ)) (fun i => ((((i.2 : ℝ) / 172 : ℝ)) : UnitAddCircle))
    (fun i => ((((i.1 : ℝ) / 172 : ℝ)) : UnitAddCircle)) 29584 29584 (by norm_num) (by norm_num) s

theorem Lam43_differentiable : Differentiable ℂ Lam43 :=
  blockLambda_differentiable _ _ _ _ _ _ _ _

theorem Lam43_eq (s : ℂ) : Lam43 s = ∑ i ∈ S43, (W43 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s := by
  unfold Lam43 blockLambda
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rfl

noncomputable def G43 (s : ℂ) : ℂ := 172 * Gnorm (Complex.log ((Real.pi : ℝ) : ℂ)) s

theorem G43_differentiable : Differentiable ℂ G43 :=
  (differentiable_const _).mul (Gnorm_differentiable _)

theorem E43_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    Lam43 s * G43 s = LSeries (fun n => (c43 n : ℂ)) s := by
  have H := lat43_hasSum hs
  rw [lseries_c43_eq H.summable, H.tsum_eq, Lam43_eq, ← Finset.sum_div]
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  unfold G43 Gnorm
  rw [hexp, Complex.cpow_neg]
  rw [div_eq_mul_inv]; congr 1; rw [mul_inv, mul_inv, inv_inv]; ring

/-- THE ANALYTIC MATCH (no arithmetic input): an entire function equal to the χ20-twisted 32a Dirichlet
    series on Re s > 3/2. -/
theorem E43_analytic : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => ((chi43 n * hc n : ℤ) : ℂ)) s :=
  ⟨fun s => Lam43 s * G43 s, Lam43_differentiable.mul G43_differentiable, fun s hs => E43_hB hs⟩


/-! ### the q-series: heat-kernel side of the same 18 blocks -/

noncomputable def latq (t : ℝ) (ab : ℤ × ℤ) : ℝ :=
  if Normd ab.1 ab.2 then ((chi43Z (ab.1 ^ 2 + ab.2 ^ 2) * ab.1 : ℤ) : ℝ) *
    Real.exp (-(Real.pi * (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℝ) * t)) else 0

theorem q43_fiber (t : ℝ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), latq t b = (c43 n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  rw [tsum_subtype (latN ⁻¹' {n}) (latq t)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (latq t) b
        = ∑ b ∈ hcS n, ((chi43Z (n : ℤ) * b.1 : ℤ) : ℝ) * Real.exp (-(Real.pi * n * t)) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold latq
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_mul]
    have hc' : ((c43 n : ℤ) : ℝ) = ∑ b ∈ hcS n, ((chi43Z (n : ℤ) * b.1 : ℤ) : ℝ) := by
      rw [c43, chi43, hc_def, Finset.mul_sum, Int.cast_sum]
    rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold latq
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

lemma latq_block (t : ℝ) (r q : ℤ) (m n : ℤ) :
    latq t (172 * n + r, 172 * m + q) = (W43 r q : ℝ) * (((172 * n + r : ℤ) : ℝ) *
      Real.exp (-(Real.pi * ((((172 * n + r : ℤ) : ℝ)) ^ 2 + (((172 * m + q : ℤ) : ℝ)) ^ 2) * t))) := by
  have hN : Normd (172 * n + r) (172 * m + q) ↔ Normd r q := by unfold Normd; omega
  have hchi : chi43Z ((172 * n + r) ^ 2 + (172 * m + q) ^ 2) = chi43Z (r ^ 2 + q ^ 2) := by
    rw [show (172 * n + r) ^ 2 + (172 * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + 172 * (172 * n ^ 2 + 2 * n * r + 172 * m ^ 2 + 2 * m * q) by ring, chi43Z_add20]
  unfold latq W43
  simp only
  by_cases h : Normd r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

noncomputable def blkQ (t : ℝ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℝ :=
  if (ab.1 % 172, ab.2 % 172) = i then latq t ab else 0

theorem latq_eq_sum (t : ℝ) (ab : ℤ × ℤ) : latq t ab = ∑ i ∈ S43, blkQ t i ab := by
  unfold blkQ
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold latq
    rw [if_neg]
    intro hN
    apply h
    rw [mem_S43]
    unfold Normd at *
    simp only
    omega

theorem blkQ_hasSum {t : ℝ} (ht : 0 < t) (i : ℤ × ℤ) (hi : i ∈ S43) :
    HasSum (blkQ t i) (172 * ((W43 i.1 i.2 : ℝ) *
      (evenKernel ((((i.2 : ℝ) / 172 : ℝ)) : UnitAddCircle) (29584 * t) *
        oddKernel ((((i.1 : ℝ) / 172 : ℝ)) : UnitAddCircle) (29584 * t)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_S43] at hi
  obtain ⟨hr, hq, hN⟩ := hi
  simp only at hr hq hN ⊢
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (172 * mn.2 + r, 172 * mn.1 + q)
  have he : Function.Injective e := by
    intro x y h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hoff : ∀ ab ∉ Set.range e, blkQ t (r, q) ab = 0 := by
    intro ab hab
    unfold blkQ
    rw [if_neg]
    intro hrq
    apply hab
    simp only [Prod.mk.injEq] at hrq
    refine ⟨(ab.2 / 172, ab.1 / 172), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> omega
  rw [← he.hasSum_iff hoff]
  have hB := (theta_product_hasSumS ((q : ℝ) / 172) ((r : ℝ) / 172) 29584 29584 (by norm_num) (by norm_num) ht).mul_left
    (172 * (W43 r q : ℝ))
  rw [← mul_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkQ t (r, q) (172 * mn.2 + r, 172 * mn.1 + q) = _
  unfold blkQ
  rw [if_pos (by rw [Prod.mk.injEq]; constructor <;> omega), latq_block t r q mn.1 mn.2]
  have hx : -Real.pi * ((mn.1 : ℝ) + (q : ℝ) / 172) ^ 2 * (29584 * t) +
      -Real.pi * ((mn.2 : ℝ) + (r : ℝ) / 172) ^ 2 * (29584 * t) =
      -(Real.pi * ((((172 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((172 * mn.1 + q : ℤ) : ℝ)) ^ 2) * t) := by
    push_cast; ring
  rw [← hx, Real.exp_add]
  push_cast
  ring

theorem latq_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (latq t) (∑ i ∈ S43, 172 * ((W43 i.1 i.2 : ℝ) *
      (evenKernel ((((i.2 : ℝ) / 172 : ℝ)) : UnitAddCircle) (29584 * t) *
        oddKernel ((((i.1 : ℝ) / 172 : ℝ)) : UnitAddCircle) (29584 * t)))) := by
  have h := hasSum_sum (fun i hi => blkQ_hasSum ht i hi)
  rw [show latq t = fun ab => _ from funext (fun ab => latq_eq_sum t ab)]
  exact h

theorem F43_qseries (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ S43, (W43 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 172 : ℝ)) : UnitAddCircle) (29584 * t) *
        oddKernel ((((i.1 : ℝ) / 172 : ℝ)) : UnitAddCircle) (29584 * t)))
      = (1 / 172) * ∑' n : ℕ, (c43 n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  have H := latq_hasSum ht
  have h2 := H.tsum_fiberwise latN
  simp only [q43_fiber] at h2
  rw [h2.tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem F43_qseries_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (c43 n : ℝ) * Real.exp (-(Real.pi * n * t)))
      (172 * ∑ i ∈ S43, (W43 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 172 : ℝ)) : UnitAddCircle) (29584 * t) *
        oddKernel ((((i.1 : ℝ) / 172 : ℝ)) : UnitAddCircle) (29584 * t))) := by
  have H := latq_hasSum ht
  have h2 := H.tsum_fiberwise latN
  simp only [q43_fiber] at h2
  rw [Finset.mul_sum]
  exact h2

theorem F43_qseries_x (x : ℝ) (hx : 0 < x) :
    (∑ i ∈ S43, (W43 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 172 : ℝ)) : UnitAddCircle) x *
        oddKernel ((((i.1 : ℝ) / 172 : ℝ)) : UnitAddCircle) x))
      = (1 / 172) * ∑' n : ℕ, (c43 n : ℝ) * Real.exp (-(Real.pi * n * x / 29584)) := by
  have h := F43_qseries (x / 29584) (by positivity)
  rw [show (29584 : ℝ) * (x / 29584) = x by ring] at h
  rw [h]
  congr 1
  refine tsum_congr (fun n => ?_)
  congr 2
  ring

end E43L

theorem chi43_bridge (n : ℕ) : χ43 n = E43L.chi43 n := by
  have h1 : χ43 n = quadraticChar (ZMod 43) ((n % 43 : ℕ) : ZMod 43) := by
    rw [ZMod.natCast_mod]; rfl
  have h2 : E43L.chi43 n = E43L.chi43Z ((n % 43 : ℕ) : ℤ) := by
    unfold E43L.chi43 E43L.chi43Z
    have : ((n % 43 : ℕ) : ℤ) % 43 = (n : ℤ) % 43 := by omega
    rw [this]
  rw [h1, h2]
  have hk : n % 43 < 43 := Nat.mod_lt _ (by norm_num)
  generalize n % 43 = k at hk ⊢
  interval_cases k <;> first | decide | rfl | (simp [E43L.chi43Z]; decide)

theorem c43_eq_E43_LFunction (n : ℕ) (hn : n ≠ 0) : E43L.c43 n = E43Q.LFunction n := by
  rw [E43_coeff_match_final n hn, E32_LFunction_eq_hc, E43L.c43, chi43_bridge]

section E43Final
open HurwitzZeta Filter Asymptotics MeasureTheory Set

theorem E43F_mellinConvergent_of_zero (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    MellinConvergent P.f s := by
  have h := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  unfold MellinConvergent at h ⊢
  refine h.congr_fun_ae ?_
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    simpa using (Set.countable_singleton (1 : ℝ)).ae_notMem volume
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hnull] with x hx0 hx1
  congr 1
  show P.f_modif x = P.f x
  simp only [WeakFEPair.f_modif, h0, hg, sub_zero, smul_zero, Pi.add_apply]
  rcases lt_or_gt_of_ne hx1 with h | h
  · rw [indicator_of_notMem (by simp; linarith), indicator_of_mem (by exact ⟨hx0, h⟩)]; simp
  · rw [indicator_of_mem (by exact h), indicator_of_notMem (by simp; intro _; linarith)]; simp

theorem E43F_blkK_mc (r q : ℤ) (s : ℂ) : MellinConvergent (E43L.blkK r q) s :=
  E43F_mellinConvergent_of_zero (cmFEPairS ((((q : ℝ) / 172 : ℝ)) : UnitAddCircle)
    ((((r : ℝ) / 172 : ℝ)) : UnitAddCircle) 29584 29584 (by norm_num) (by norm_num)) rfl rfl s

theorem E43F_mellin_sum (s : ℂ) :
    mellin (fun t => ∑ i ∈ E43L.S43, (E43L.W43 i.1 i.2 : ℂ) * E43L.blkK i.1 i.2 t) s = E43L.Lam43 s := by
  rw [E43L.Lam43_eq]
  unfold mellin
  simp_rw [Finset.smul_sum]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← integral_const_mul]
    congr 1; funext t
    simp only [smul_eq_mul]; ring
  · intro i _
    have h := (E43F_blkK_mc i.1 i.2 s).const_smul (E43L.W43 i.1 i.2 : ℂ)
    unfold MellinConvergent at h
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]; try ring

noncomputable def Fr43 (x : ℝ) : ℝ := ∑ i ∈ E43L.S43, (E43L.W43 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 172 : ℝ)) : UnitAddCircle) x * oddKernel ((((i.1 : ℝ) / 172 : ℝ)) : UnitAddCircle) x)

theorem Fr43_cast400 (t : ℝ) :
    ((Fr43 (29584 * t) : ℝ) : ℂ) = ∑ i ∈ E43L.S43, (E43L.W43 i.1 i.2 : ℂ) * E43L.blkK i.1 i.2 t := by
  simp only [Fr43, E43L.blkK, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]

theorem Fr43_mellin (s : ℂ) : mellin (fun x => ((Fr43 x : ℝ) : ℂ)) s = (29584 : ℂ) ^ s * E43L.Lam43 s := by
  have h := mellin_comp_mul_left (fun x => ((Fr43 x : ℝ) : ℂ)) s (by norm_num : (0 : ℝ) < 29584)
  simp only [Fr43_cast400] at h
  rw [E43F_mellin_sum, smul_eq_mul] at h
  have h4' : ((29584 : ℝ) : ℂ) = (29584 : ℂ) := by norm_num
  rw [h4'] at h
  have h4 : (29584 : ℂ) ≠ 0 := by norm_num
  have hc : (29584 : ℂ) ^ s * (29584 : ℂ) ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ h4]; simp
  rw [h, ← mul_assoc, hc, one_mul]

theorem E43F_LSeries_c43 (s : ℂ) :
    _root_.LSeries (fun n => (E43L.c43 n : ℂ)) s = E43Q.toAffine.LSeries s := by
  show _root_.LSeries (fun n => (E43L.c43 n : ℂ)) s = _root_.LSeries (fun n => ((E43Q.LFunction n : ℤ) : ℂ)) s
  unfold _root_.LSeries
  congr 1; funext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, c43_eq_E43_LFunction n hn]

theorem Fr43_match (s : ℂ) (hs : 3 / 2 < s.re) :
    mellin (fun x => ((Fr43 x : ℝ) : ℂ)) s * ((29584 : ℂ) ^ (-s) * E43L.G43 s) = E43Q.toAffine.LSeries s := by
  rw [Fr43_mellin]
  have h4 : (29584 : ℂ) ≠ 0 := by norm_num
  have hc : (29584 : ℂ) ^ s * (29584 : ℂ) ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ h4]; simp
  calc (29584 : ℂ) ^ s * E43L.Lam43 s * ((29584 : ℂ) ^ (-s) * E43L.G43 s)
      = ((29584 : ℂ) ^ s * (29584 : ℂ) ^ (-s)) * (E43L.Lam43 s * E43L.G43 s) := by ring
    _ = _root_.LSeries (fun n => (E43L.c43 n : ℂ)) s := by rw [hc, one_mul, E43L.E43_hB hs]
    _ = E43Q.toAffine.LSeries s := E43F_LSeries_c43 s

theorem Fr43_ser (x : ℝ) (hx : 0 < x) :
    Fr43 x = (1 / 172) * ∑' k : ℕ, ((E43Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(2 * Real.pi / Real.sqrt 59168 / Real.sqrt 59168 * (k + 1) * x)) := by
  have hs : Real.sqrt 59168 * Real.sqrt 59168 = 59168 := Real.mul_self_sqrt (by norm_num)
  have hT : (∑' k : ℕ, ((E43Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(2 * Real.pi / Real.sqrt 59168 / Real.sqrt 59168 * (k + 1) * x))) =
      ∑' k : ℕ, ((E43L.c43 (k + 1) : ℤ) : ℝ) * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) * (x / 29584))) := by
    refine tsum_congr (fun k => ?_)
    rw [c43_eq_E43_LFunction (k + 1) (Nat.succ_ne_zero k), div_div, hs]
    congr 1; congr 1; push_cast; ring
  rw [hT]
  have H := E43L.F43_qseries_hasSum (x / 29584) (by positivity)
  rw [show (29584 : ℝ) * (x / 29584) = x by ring] at H
  have h0 := H.summable.tsum_eq_zero_add
  rw [H.tsum_eq] at h0
  simp only [E43L.c43_zero, Int.cast_zero, zero_mul, zero_add] at h0
  unfold Fr43
  linear_combination (1 / 172 : ℝ) * h0

theorem Fr43_cont : ContinuousOn Fr43 (Ioi 0) := by
  have h := block_sum_continuousOn E43L.S43 (fun i => (E43L.W43 i.1 i.2 : ℝ))
    (fun i => ((((i.2 : ℝ) / 172 : ℝ)) : UnitAddCircle)) (fun i => ((((i.1 : ℝ) / 172 : ℝ)) : UnitAddCircle))
    1 1 one_pos one_pos
  refine h.congr (fun x _ => ?_)
  simp only [Fr43, one_mul]

theorem Fr43_decay : ∃ d > 0, (fun x => Fr43 x) =O[atTop] (fun x => Real.exp (-d * x)) := by
  obtain ⟨d, hd, h⟩ := block_sum_decay E43L.S43 (fun i => (E43L.W43 i.1 i.2 : ℝ))
    (fun i => ((((i.2 : ℝ) / 172 : ℝ)) : UnitAddCircle)) (fun i => ((((i.1 : ℝ) / 172 : ℝ)) : UnitAddCircle))
    1 one_pos
  exact ⟨d, hd, h.congr_left (fun x => by simp only [Fr43, one_mul])⟩

theorem Gr43_diff : Differentiable ℂ (fun s : ℂ => (29584 : ℂ) ^ (-s) * E43L.G43 s) :=
  (differentiable_id.neg.const_cpow (Or.inl (by norm_num))).mul E43L.G43_differentiable

theorem Gr43_one : (29584 : ℂ) ^ (-(1 : ℂ)) * E43L.G43 1 ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  · unfold E43L.G43; exact mul_ne_zero (by norm_num) (Gnorm_one_ne_zero _)

end E43Final

