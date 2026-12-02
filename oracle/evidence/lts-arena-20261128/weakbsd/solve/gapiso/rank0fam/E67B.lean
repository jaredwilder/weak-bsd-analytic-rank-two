import E67A

open IsDedekindDomain WithZero IsDiscreteValuationRing

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 200000

open E67T

namespace E67L
open HurwitzZeta Filter Asymptotics

/-- χ20 = Kronecker symbol (268/·) = (3/·) on odd n, as a function of n mod 268. -/
def chi67Z (n : ℤ) : ℤ :=
  if n % 67 = 0 then 0 else if n % 67 = 1 ∨ n % 67 = 4 ∨ n % 67 = 6 ∨ n % 67 = 9 ∨ n % 67 = 10 ∨ n % 67 = 14 ∨ n % 67 = 15 ∨ n % 67 = 16 ∨ n % 67 = 17 ∨ n % 67 = 19 ∨ n % 67 = 21 ∨ n % 67 = 22 ∨ n % 67 = 23 ∨ n % 67 = 24 ∨ n % 67 = 25 ∨ n % 67 = 26 ∨ n % 67 = 29 ∨ n % 67 = 33 ∨ n % 67 = 35 ∨ n % 67 = 36 ∨ n % 67 = 37 ∨ n % 67 = 39 ∨ n % 67 = 40 ∨ n % 67 = 47 ∨ n % 67 = 49 ∨ n % 67 = 54 ∨ n % 67 = 55 ∨ n % 67 = 56 ∨ n % 67 = 59 ∨ n % 67 = 60 ∨ n % 67 = 62 ∨ n % 67 = 64 ∨ n % 67 = 65 then 1 else -1

def chi67 (n : ℕ) : ℤ := chi67Z (n : ℤ)

lemma chi67Z_add20 (a k : ℤ) : chi67Z (a + 268 * k) = chi67Z a := by
  unfold chi67Z; rw [show a + 268 * k = a + 67 * (4 * k) by ring, Int.add_mul_emod_self_left]

/-- block weight: residue class (r, q) of (x mod 268, y mod 268). -/
def W67 (r q : ℤ) : ℤ := if Normd r q then chi67Z (r ^ 2 + q ^ 2) else 0

/-- the twisted coefficient c67 n = χ20(n) · c32(n). -/
def c67 (n : ℕ) : ℤ := chi67 n * hc n

/-- the twisted lattice summand. -/
noncomputable def lat67 (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if Normd ab.1 ab.2 then ((chi67Z (ab.1 ^ 2 + ab.2 ^ 2) * ab.1 : ℤ) : ℂ) /
    (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℂ) ^ s else 0

lemma c67_zero : c67 0 = 0 := by simp [c67, chi67, chi67Z]

theorem c67_fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), lat67 s b = LSeries.term (fun m => (c67 m : ℂ)) s n := by
  rw [tsum_subtype (latN ⁻¹' {n}) (lat67 s)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (lat67 s) b
        = ∑ b ∈ hcS n, ((chi67Z (n : ℤ) * b.1 : ℤ) : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold lat67
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((c67 n : ℤ) : ℂ) = ∑ b ∈ hcS n, ((chi67Z (n : ℤ) * b.1 : ℤ) : ℂ) := by
      rw [c67, chi67, hc_def, Finset.mul_sum, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [← hc', c67_zero]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold lat67
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem lseries_c67_eq {s : ℂ} (hs : Summable (lat67 s)) :
    LSeries (fun m => (c67 m : ℂ)) s = ∑' ab, lat67 s ab := by
  have h := hs.hasSum.tsum_fiberwise latN
  simp only [c67_fiber_tsum] at h
  exact h.tsum_eq

/-! ### one scaled block, generic in the residue class (r, q), r odd -/

theorem blk_summable {σ : ℝ} (hσ : 3 / 2 < σ) (r q : ℤ) :
    Summable fun mn : ℤ × ℤ => |((268 * mn.2 + r : ℤ) : ℝ)| /
      ((((268 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((268 * mn.1 + q : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![268 * mn.2 + r, 268 * mn.1 + q]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

theorem blk_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / 268 : ℝ) : ℂ) / ((Real.pi * (71824 * (y / 268) ^ 2 + 71824 * (x / 268) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 268 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrw : Real.pi * (71824 * (y / 268) ^ 2 + 71824 * (x / 268) ^ 2) = Real.pi * (x ^ 2 + y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

lemma blk_norm_term (m n r q : ℤ) (hr : r % 2 = 1) {σ : ℝ} :
    ‖(((n : ℝ) + (r : ℝ) / 268 : ℝ) : ℂ)‖ /
        (Real.pi * (71824 * ((m : ℝ) + (q : ℝ) / 268) ^ 2 + 71824 * ((n : ℝ) + (r : ℝ) / 268) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / 268 *
        (|((268 * n + r : ℤ) : ℝ)| / ((((268 * n + r : ℤ) : ℝ)) ^ 2 + (((268 * m + q : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (((268 * n + r : ℤ) : ℝ)) ^ 2 + (((268 * m + q : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (71824 * ((m : ℝ) + (q : ℝ) / 268) ^ 2 + 71824 * ((n : ℝ) + (r : ℝ) / 268) ^ 2) =
      Real.pi * ((((268 * n + r : ℤ) : ℝ)) ^ 2 + (((268 * m + q : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + (r : ℝ) / 268 : ℝ) : ℂ)‖ = |((268 * n + r : ℤ) : ℝ)| / 268 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + (r : ℝ) / 268 = (268 * n + r) / 268 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((268 * n + r : ℤ) : ℝ)) ^ 2 + (((268 * m + q : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((268 * n + r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (268 * n + r : ℤ) ≠ 0 by omega)
    have : 0 < (((268 * n + r : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((268 * m + q : ℤ) : ℝ))]
  · have h2 : ((((268 * n + r : ℤ) : ℝ)) ^ 2 + (((268 * m + q : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

/-- the block kernel: evenKernel in y (shift q/268), oddKernel in x (shift r/268), both scaled by 71824. -/
noncomputable def blkK (r q : ℤ) (t : ℝ) : ℂ :=
  ((evenKernel ((((q : ℝ) / 268 : ℝ)) : UnitAddCircle) (71824 * t) *
    oddKernel ((((r : ℝ) / 268 : ℝ)) : UnitAddCircle) (71824 * t) : ℝ) : ℂ)

theorem blk_mellin (r q : ℤ) (hr : r % 2 = 1) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 268 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((268 * mn.2 + r : ℤ) : ℝ) : ℂ) /
          (((((268 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((268 * mn.1 + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (blkK r q) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + (r : ℝ) / 268 : ℝ) : ℂ)‖ /
      (Real.pi * (71824 * ((mn.1 : ℝ) + (q : ℝ) / 268) ^ 2 + 71824 * ((mn.2 : ℝ) + (r : ℝ) / 268) ^ 2)) ^ s.re := by
    have := ((blk_summable hs r q).mul_left (Real.pi ^ (-s.re) / 268))
    refine this.congr fun mn => ?_
    rw [blk_norm_term _ _ _ _ hr]
  have h := theta_product_mellinS ((q : ℝ) / 268) ((r : ℝ) / 268) 71824 71824 (by norm_num) (by norm_num)
    (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((268 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((268 * mn.1 + q : ℤ) : ℝ)) ^ 2 := by
    have : ((268 * mn.2 + r : ℤ) : ℝ) ≠ 0 := by
      have : (268 * mn.2 + r : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := blk_term_scale (((268 * mn.2 + r : ℤ) : ℝ)) (((268 * mn.1 + q : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + (r : ℝ) / 268) = ((268 * mn.2 + r : ℤ) : ℝ) / 268 := by push_cast; ring
  have e2 : Real.pi * (71824 * ((mn.1 : ℝ) + (q : ℝ) / 268) ^ 2 + 71824 * (((268 * mn.2 + r : ℤ) : ℝ) / 268) ^ 2) =
      Real.pi * (71824 * (((268 * mn.1 + q : ℤ) : ℝ) / 268) ^ 2 + 71824 * (((268 * mn.2 + r : ℤ) : ℝ) / 268) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]

/-! ### the residue-class split -/

/-- the 18 residue classes (x mod 268, y mod 268) carrying Normd (two of them have weight 0). -/
def S67 : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) 268 ×ˢ Finset.Ico (0 : ℤ) 268).filter (fun i => Normd i.1 i.2)

lemma mem_S67 {i : ℤ × ℤ} : i ∈ S67 ↔ (0 ≤ i.1 ∧ i.1 < 268) ∧ (0 ≤ i.2 ∧ i.2 < 268) ∧ Normd i.1 i.2 := by
  unfold S67
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, and_assoc]

noncomputable def blkF (s : ℂ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℂ :=
  if (ab.1 % 268, ab.2 % 268) = i then lat67 s ab else 0

theorem lat67_eq_sum (s : ℂ) (ab : ℤ × ℤ) : lat67 s ab = ∑ i ∈ S67, blkF s i ab := by
  unfold blkF
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold lat67
    rw [if_neg]
    intro hN
    apply h
    rw [mem_S67]
    unfold Normd at *
    simp only
    omega

lemma lat67_block (s : ℂ) (r q : ℤ) (hr : 0 ≤ r ∧ r < 268) (hq : 0 ≤ q ∧ q < 268) (m n : ℤ) :
    lat67 s (268 * n + r, 268 * m + q) = (W67 r q : ℂ) *
      ((((268 * n + r : ℤ) : ℝ) : ℂ) /
        (((((268 * n + r : ℤ) : ℝ)) ^ 2 + (((268 * m + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s) := by
  have hN : Normd (268 * n + r) (268 * m + q) ↔ Normd r q := by unfold Normd; omega
  have hchi : chi67Z ((268 * n + r) ^ 2 + (268 * m + q) ^ 2) = chi67Z (r ^ 2 + q ^ 2) := by
    rw [show (268 * n + r) ^ 2 + (268 * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + 268 * (268 * n ^ 2 + 2 * n * r + 268 * m ^ 2 + 2 * m * q) by ring, chi67Z_add20]
  unfold lat67 W67
  simp only
  by_cases h : Normd r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

theorem blkF_hasSum {s : ℂ} (hs : 3 / 2 < s.re) (i : ℤ × ℤ) (hi : i ∈ S67) :
    HasSum (blkF s i) ((W67 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 268 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_S67] at hi
  obtain ⟨hr, hq, hN⟩ := hi
  simp only at hr hq hN ⊢
  have hr2 : r % 2 = 1 := hN.1
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 268 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  have hK : Complex.Gamma s * ((1 / 268 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := mul_ne_zero hΓ hc
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (268 * mn.2 + r, 268 * mn.1 + q)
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
    refine ⟨(ab.2 / 268, ab.1 / 268), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> omega
  rw [← he.hasSum_iff hoff]
  have hB := ((blk_mellin r q hr2 hs).div_const
    (Complex.Gamma s * ((1 / 268 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))).mul_left (W67 r q : ℂ)
  rw [mul_div_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkF s (r, q) (268 * mn.2 + r, 268 * mn.1 + q) = _
  unfold blkF
  rw [if_pos (by rw [Prod.mk.injEq]; constructor <;> omega), lat67_block s r q hr hq mn.1 mn.2]
  rw [← mul_assoc (Complex.Gamma s), mul_div_cancel_left₀ _ hK]

theorem lat67_hasSum {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (lat67 s) (∑ i ∈ S67, (W67 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 268 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have h := hasSum_sum (fun i hi => blkF_hasSum hs i hi)
  rw [show lat67 s = fun ab => _ from funext (fun ab => lat67_eq_sum s ab)]
  exact h

/-! ### the completed L-function: 18 weighted scaled CM pairs (blockLambda), times an entire normalizer -/

noncomputable def Lam67 (s : ℂ) : ℂ :=
  blockLambda S67 (fun i => (W67 i.1 i.2 : ℂ)) (fun i => ((((i.2 : ℝ) / 268 : ℝ)) : UnitAddCircle))
    (fun i => ((((i.1 : ℝ) / 268 : ℝ)) : UnitAddCircle)) 71824 71824 (by norm_num) (by norm_num) s

theorem Lam67_differentiable : Differentiable ℂ Lam67 :=
  blockLambda_differentiable _ _ _ _ _ _ _ _

theorem Lam67_eq (s : ℂ) : Lam67 s = ∑ i ∈ S67, (W67 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s := by
  unfold Lam67 blockLambda
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rfl

noncomputable def G67 (s : ℂ) : ℂ := 268 * Gnorm (Complex.log ((Real.pi : ℝ) : ℂ)) s

theorem G67_differentiable : Differentiable ℂ G67 :=
  (differentiable_const _).mul (Gnorm_differentiable _)

theorem E67_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    Lam67 s * G67 s = LSeries (fun n => (c67 n : ℂ)) s := by
  have H := lat67_hasSum hs
  rw [lseries_c67_eq H.summable, H.tsum_eq, Lam67_eq, ← Finset.sum_div]
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  unfold G67 Gnorm
  rw [hexp, Complex.cpow_neg]
  rw [div_eq_mul_inv]; congr 1; rw [mul_inv, mul_inv, inv_inv]; ring

/-- THE ANALYTIC MATCH (no arithmetic input): an entire function equal to the χ20-twisted 32a Dirichlet
    series on Re s > 3/2. -/
theorem E67_analytic : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => ((chi67 n * hc n : ℤ) : ℂ)) s :=
  ⟨fun s => Lam67 s * G67 s, Lam67_differentiable.mul G67_differentiable, fun s hs => E67_hB hs⟩


/-! ### the q-series: heat-kernel side of the same 18 blocks -/

noncomputable def latq (t : ℝ) (ab : ℤ × ℤ) : ℝ :=
  if Normd ab.1 ab.2 then ((chi67Z (ab.1 ^ 2 + ab.2 ^ 2) * ab.1 : ℤ) : ℝ) *
    Real.exp (-(Real.pi * (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℝ) * t)) else 0

theorem q67_fiber (t : ℝ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), latq t b = (c67 n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  rw [tsum_subtype (latN ⁻¹' {n}) (latq t)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (latq t) b
        = ∑ b ∈ hcS n, ((chi67Z (n : ℤ) * b.1 : ℤ) : ℝ) * Real.exp (-(Real.pi * n * t)) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold latq
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_mul]
    have hc' : ((c67 n : ℤ) : ℝ) = ∑ b ∈ hcS n, ((chi67Z (n : ℤ) * b.1 : ℤ) : ℝ) := by
      rw [c67, chi67, hc_def, Finset.mul_sum, Int.cast_sum]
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
    latq t (268 * n + r, 268 * m + q) = (W67 r q : ℝ) * (((268 * n + r : ℤ) : ℝ) *
      Real.exp (-(Real.pi * ((((268 * n + r : ℤ) : ℝ)) ^ 2 + (((268 * m + q : ℤ) : ℝ)) ^ 2) * t))) := by
  have hN : Normd (268 * n + r) (268 * m + q) ↔ Normd r q := by unfold Normd; omega
  have hchi : chi67Z ((268 * n + r) ^ 2 + (268 * m + q) ^ 2) = chi67Z (r ^ 2 + q ^ 2) := by
    rw [show (268 * n + r) ^ 2 + (268 * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + 268 * (268 * n ^ 2 + 2 * n * r + 268 * m ^ 2 + 2 * m * q) by ring, chi67Z_add20]
  unfold latq W67
  simp only
  by_cases h : Normd r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

noncomputable def blkQ (t : ℝ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℝ :=
  if (ab.1 % 268, ab.2 % 268) = i then latq t ab else 0

theorem latq_eq_sum (t : ℝ) (ab : ℤ × ℤ) : latq t ab = ∑ i ∈ S67, blkQ t i ab := by
  unfold blkQ
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold latq
    rw [if_neg]
    intro hN
    apply h
    rw [mem_S67]
    unfold Normd at *
    simp only
    omega

theorem blkQ_hasSum {t : ℝ} (ht : 0 < t) (i : ℤ × ℤ) (hi : i ∈ S67) :
    HasSum (blkQ t i) (268 * ((W67 i.1 i.2 : ℝ) *
      (evenKernel ((((i.2 : ℝ) / 268 : ℝ)) : UnitAddCircle) (71824 * t) *
        oddKernel ((((i.1 : ℝ) / 268 : ℝ)) : UnitAddCircle) (71824 * t)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_S67] at hi
  obtain ⟨hr, hq, hN⟩ := hi
  simp only at hr hq hN ⊢
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (268 * mn.2 + r, 268 * mn.1 + q)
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
    refine ⟨(ab.2 / 268, ab.1 / 268), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> omega
  rw [← he.hasSum_iff hoff]
  have hB := (theta_product_hasSumS ((q : ℝ) / 268) ((r : ℝ) / 268) 71824 71824 (by norm_num) (by norm_num) ht).mul_left
    (268 * (W67 r q : ℝ))
  rw [← mul_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkQ t (r, q) (268 * mn.2 + r, 268 * mn.1 + q) = _
  unfold blkQ
  rw [if_pos (by rw [Prod.mk.injEq]; constructor <;> omega), latq_block t r q mn.1 mn.2]
  have hx : -Real.pi * ((mn.1 : ℝ) + (q : ℝ) / 268) ^ 2 * (71824 * t) +
      -Real.pi * ((mn.2 : ℝ) + (r : ℝ) / 268) ^ 2 * (71824 * t) =
      -(Real.pi * ((((268 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((268 * mn.1 + q : ℤ) : ℝ)) ^ 2) * t) := by
    push_cast; ring
  rw [← hx, Real.exp_add]
  push_cast
  ring

theorem latq_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (latq t) (∑ i ∈ S67, 268 * ((W67 i.1 i.2 : ℝ) *
      (evenKernel ((((i.2 : ℝ) / 268 : ℝ)) : UnitAddCircle) (71824 * t) *
        oddKernel ((((i.1 : ℝ) / 268 : ℝ)) : UnitAddCircle) (71824 * t)))) := by
  have h := hasSum_sum (fun i hi => blkQ_hasSum ht i hi)
  rw [show latq t = fun ab => _ from funext (fun ab => latq_eq_sum t ab)]
  exact h

theorem F67_qseries (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ S67, (W67 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 268 : ℝ)) : UnitAddCircle) (71824 * t) *
        oddKernel ((((i.1 : ℝ) / 268 : ℝ)) : UnitAddCircle) (71824 * t)))
      = (1 / 268) * ∑' n : ℕ, (c67 n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  have H := latq_hasSum ht
  have h2 := H.tsum_fiberwise latN
  simp only [q67_fiber] at h2
  rw [h2.tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem F67_qseries_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (c67 n : ℝ) * Real.exp (-(Real.pi * n * t)))
      (268 * ∑ i ∈ S67, (W67 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 268 : ℝ)) : UnitAddCircle) (71824 * t) *
        oddKernel ((((i.1 : ℝ) / 268 : ℝ)) : UnitAddCircle) (71824 * t))) := by
  have H := latq_hasSum ht
  have h2 := H.tsum_fiberwise latN
  simp only [q67_fiber] at h2
  rw [Finset.mul_sum]
  exact h2

theorem F67_qseries_x (x : ℝ) (hx : 0 < x) :
    (∑ i ∈ S67, (W67 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 268 : ℝ)) : UnitAddCircle) x *
        oddKernel ((((i.1 : ℝ) / 268 : ℝ)) : UnitAddCircle) x))
      = (1 / 268) * ∑' n : ℕ, (c67 n : ℝ) * Real.exp (-(Real.pi * n * x / 71824)) := by
  have h := F67_qseries (x / 71824) (by positivity)
  rw [show (71824 : ℝ) * (x / 71824) = x by ring] at h
  rw [h]
  congr 1
  refine tsum_congr (fun n => ?_)
  congr 2
  ring

end E67L

theorem chi67_bridge (n : ℕ) : χ67 n = E67L.chi67 n := by
  have h1 : χ67 n = quadraticChar (ZMod 67) ((n % 67 : ℕ) : ZMod 67) := by
    rw [ZMod.natCast_mod]; rfl
  have h2 : E67L.chi67 n = E67L.chi67Z ((n % 67 : ℕ) : ℤ) := by
    unfold E67L.chi67 E67L.chi67Z
    have : ((n % 67 : ℕ) : ℤ) % 67 = (n : ℤ) % 67 := by omega
    rw [this]
  rw [h1, h2]
  have hk : n % 67 < 67 := Nat.mod_lt _ (by norm_num)
  generalize n % 67 = k at hk ⊢
  interval_cases k <;> first | decide | rfl | (simp [E67L.chi67Z]; decide)

theorem c67_eq_E67_LFunction (n : ℕ) (hn : n ≠ 0) : E67L.c67 n = E67Q.LFunction n := by
  rw [E67_coeff_match_final n hn, E32_LFunction_eq_hc, E67L.c67, chi67_bridge]

section E67Final
open HurwitzZeta Filter Asymptotics MeasureTheory Set

theorem E67F_mellinConvergent_of_zero (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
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

theorem E67F_blkK_mc (r q : ℤ) (s : ℂ) : MellinConvergent (E67L.blkK r q) s :=
  E67F_mellinConvergent_of_zero (cmFEPairS ((((q : ℝ) / 268 : ℝ)) : UnitAddCircle)
    ((((r : ℝ) / 268 : ℝ)) : UnitAddCircle) 71824 71824 (by norm_num) (by norm_num)) rfl rfl s

theorem E67F_mellin_sum (s : ℂ) :
    mellin (fun t => ∑ i ∈ E67L.S67, (E67L.W67 i.1 i.2 : ℂ) * E67L.blkK i.1 i.2 t) s = E67L.Lam67 s := by
  rw [E67L.Lam67_eq]
  unfold mellin
  simp_rw [Finset.smul_sum]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← integral_const_mul]
    congr 1; funext t
    simp only [smul_eq_mul]; ring
  · intro i _
    have h := (E67F_blkK_mc i.1 i.2 s).const_smul (E67L.W67 i.1 i.2 : ℂ)
    unfold MellinConvergent at h
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]; try ring

noncomputable def Fr67 (x : ℝ) : ℝ := ∑ i ∈ E67L.S67, (E67L.W67 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 268 : ℝ)) : UnitAddCircle) x * oddKernel ((((i.1 : ℝ) / 268 : ℝ)) : UnitAddCircle) x)

theorem Fr67_cast400 (t : ℝ) :
    ((Fr67 (71824 * t) : ℝ) : ℂ) = ∑ i ∈ E67L.S67, (E67L.W67 i.1 i.2 : ℂ) * E67L.blkK i.1 i.2 t := by
  simp only [Fr67, E67L.blkK, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]

theorem Fr67_mellin (s : ℂ) : mellin (fun x => ((Fr67 x : ℝ) : ℂ)) s = (71824 : ℂ) ^ s * E67L.Lam67 s := by
  have h := mellin_comp_mul_left (fun x => ((Fr67 x : ℝ) : ℂ)) s (by norm_num : (0 : ℝ) < 71824)
  simp only [Fr67_cast400] at h
  rw [E67F_mellin_sum, smul_eq_mul] at h
  have h4' : ((71824 : ℝ) : ℂ) = (71824 : ℂ) := by norm_num
  rw [h4'] at h
  have h4 : (71824 : ℂ) ≠ 0 := by norm_num
  have hc : (71824 : ℂ) ^ s * (71824 : ℂ) ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ h4]; simp
  rw [h, ← mul_assoc, hc, one_mul]

theorem E67F_LSeries_c67 (s : ℂ) :
    _root_.LSeries (fun n => (E67L.c67 n : ℂ)) s = E67Q.toAffine.LSeries s := by
  show _root_.LSeries (fun n => (E67L.c67 n : ℂ)) s = _root_.LSeries (fun n => ((E67Q.LFunction n : ℤ) : ℂ)) s
  unfold _root_.LSeries
  congr 1; funext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, c67_eq_E67_LFunction n hn]

theorem Fr67_match (s : ℂ) (hs : 3 / 2 < s.re) :
    mellin (fun x => ((Fr67 x : ℝ) : ℂ)) s * ((71824 : ℂ) ^ (-s) * E67L.G67 s) = E67Q.toAffine.LSeries s := by
  rw [Fr67_mellin]
  have h4 : (71824 : ℂ) ≠ 0 := by norm_num
  have hc : (71824 : ℂ) ^ s * (71824 : ℂ) ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ h4]; simp
  calc (71824 : ℂ) ^ s * E67L.Lam67 s * ((71824 : ℂ) ^ (-s) * E67L.G67 s)
      = ((71824 : ℂ) ^ s * (71824 : ℂ) ^ (-s)) * (E67L.Lam67 s * E67L.G67 s) := by ring
    _ = _root_.LSeries (fun n => (E67L.c67 n : ℂ)) s := by rw [hc, one_mul, E67L.E67_hB hs]
    _ = E67Q.toAffine.LSeries s := E67F_LSeries_c67 s

theorem Fr67_ser (x : ℝ) (hx : 0 < x) :
    Fr67 x = (1 / 268) * ∑' k : ℕ, ((E67Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(2 * Real.pi / Real.sqrt 143648 / Real.sqrt 143648 * (k + 1) * x)) := by
  have hs : Real.sqrt 143648 * Real.sqrt 143648 = 143648 := Real.mul_self_sqrt (by norm_num)
  have hT : (∑' k : ℕ, ((E67Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(2 * Real.pi / Real.sqrt 143648 / Real.sqrt 143648 * (k + 1) * x))) =
      ∑' k : ℕ, ((E67L.c67 (k + 1) : ℤ) : ℝ) * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) * (x / 71824))) := by
    refine tsum_congr (fun k => ?_)
    rw [c67_eq_E67_LFunction (k + 1) (Nat.succ_ne_zero k), div_div, hs]
    congr 1; congr 1; push_cast; ring
  rw [hT]
  have H := E67L.F67_qseries_hasSum (x / 71824) (by positivity)
  rw [show (71824 : ℝ) * (x / 71824) = x by ring] at H
  have h0 := H.summable.tsum_eq_zero_add
  rw [H.tsum_eq] at h0
  simp only [E67L.c67_zero, Int.cast_zero, zero_mul, zero_add] at h0
  unfold Fr67
  linear_combination (1 / 268 : ℝ) * h0

theorem Fr67_cont : ContinuousOn Fr67 (Ioi 0) := by
  have h := block_sum_continuousOn E67L.S67 (fun i => (E67L.W67 i.1 i.2 : ℝ))
    (fun i => ((((i.2 : ℝ) / 268 : ℝ)) : UnitAddCircle)) (fun i => ((((i.1 : ℝ) / 268 : ℝ)) : UnitAddCircle))
    1 1 one_pos one_pos
  refine h.congr (fun x _ => ?_)
  simp only [Fr67, one_mul]

theorem Fr67_decay : ∃ d > 0, (fun x => Fr67 x) =O[atTop] (fun x => Real.exp (-d * x)) := by
  obtain ⟨d, hd, h⟩ := block_sum_decay E67L.S67 (fun i => (E67L.W67 i.1 i.2 : ℝ))
    (fun i => ((((i.2 : ℝ) / 268 : ℝ)) : UnitAddCircle)) (fun i => ((((i.1 : ℝ) / 268 : ℝ)) : UnitAddCircle))
    1 one_pos
  exact ⟨d, hd, h.congr_left (fun x => by simp only [Fr67, one_mul])⟩

theorem Gr67_diff : Differentiable ℂ (fun s : ℂ => (71824 : ℂ) ^ (-s) * E67L.G67 s) :=
  (differentiable_id.neg.const_cpow (Or.inl (by norm_num))).mul E67L.G67_differentiable

theorem Gr67_one : (71824 : ℂ) ^ (-(1 : ℂ)) * E67L.G67 1 ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  · unfold E67L.G67; exact mul_ne_zero (by norm_num) (Gnorm_one_ne_zero _)

end E67Final

