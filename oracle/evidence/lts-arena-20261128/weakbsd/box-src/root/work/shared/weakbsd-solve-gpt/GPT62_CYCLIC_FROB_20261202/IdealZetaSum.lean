import Mathlib
/-! Express the actual Dedekind zeta function as a summable series over
nonzero integral ideals, using the existing formal class number formula. -/
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain Asymptotics
open scoped Topology nonZeroDivisors
noncomputable section
set_option maxHeartbeats 600000
variable (K:Type*) [Field K] [NumberField K]
abbrev O := 𝓞 K
abbrev J := {I:Ideal (O K) // I≠0}
abbrev P := HeightOneSpectrum (O K)
def coeff (n:ℕ) : ℝ := Nat.card {I:Ideal (O K) // absNorm I=n}
def iw (s:ℝ) (I:J K) : ℝ := (absNorm I.val:ℝ)^(-s)
def nw (s:ℝ) (n:ℕ) : ℝ := if n=0 then 0 else coeff K n*(n:ℝ)^(-s)
def iz (s:ℝ) : ℝ := ∑' I:J K, iw K s I
def pw (s:ℝ) (p:P K) : ℝ := (absNorm p.asIdeal:ℝ)^(-s)
def ps (s:ℝ) : ℝ := ∑' p:P K,pw K s p
theorem iw_nonneg (s:ℝ) (I:J K) : 0 ≤ iw K s I := by unfold iw; positivity
theorem iw_pos (s:ℝ) (I:J K) : 0 < iw K s I := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast Nat.pos_of_ne_zero (fun h => I.property (absNorm_eq_zero_iff.mp h))
theorem coeff_nonneg (n:ℕ) : 0≤coeff K n := by unfold coeff; positivity
theorem coeff_sum_tendsto :
    Tendsto (fun n:ℕ => (∑ k∈Finset.Icc 1 n,coeff K k)/(n:ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply,Nat.cast_le,coeff,←Nat.cast_sum]
  congr 1
  rw [←add_left_inj 1,←Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n=Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1=Nat.card {I:Ideal (O K) // absNorm I=0} by simp [absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
    ←Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem nw_summable {s:ℝ} (hs:1<s) : Summable (nw K s) := by
  have hO : (fun n:ℕ => ∑ k∈Finset.Icc 1 n, coeff K k) =O[atTop]
      (fun n => (n:ℝ)^ (1:ℝ)) := by
    simp only [Real.rpow_one]
    apply isBigO_of_div_tendsto_nhds (l:=atTop) _ (dedekindZeta_residue K)
    · exact coeff_sum_tendsto K
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simp [hn.ne']
  have hh := LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (coeff_nonneg K)
      (by norm_num : (0:ℝ)≤1) (show (1:ℝ)<(s:ℂ).re from hs)
  apply Complex.summable_ofReal.mp
  apply hh.congr
  intro n
  by_cases hn:n=0
  · simp [hn,LSeries.term_def,nw]
  · rw [LSeries.term_of_ne_zero hn,nw,if_neg hn,Complex.ofReal_mul,
      Real.rpow_neg (by positivity),Complex.ofReal_inv,Complex.ofReal_cpow (by positivity),div_eq_mul_inv]
    norm_cast

theorem fiber_card (n:ℕ) (hn:n≠0) :
    Nat.card {I:J K // absNorm I.val=n}=Nat.card {I:Ideal (O K) // absNorm I=n} := by
  let e : {I:J K // absNorm I.val=n} ≃ {I:Ideal (O K) // absNorm I=n} :=
    { toFun := fun I => ⟨I.val.val,I.property⟩
      invFun := fun I => ⟨⟨I.val,fun h => hn (I.property.symm.trans (absNorm_eq_zero_iff.mpr h))⟩,I.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

theorem enn_fiber (s:ℝ) (n:ℕ) :
    (∑' I:{I:J K // absNorm I.val=n}, ENNReal.ofReal (iw K s I.val)) =
       ENNReal.ofReal (nw K s n) := by
  by_cases hn:n=0
  · subst n
    haveI : IsEmpty {I:J K // absNorm I.val=0} := ⟨fun I => I.val.property (absNorm_eq_zero_iff.mp I.property)⟩
    simp [nw]
  · haveI : Finite {I:Ideal (O K) // absNorm I=n} := finite_setOfPred_absNorm_eq n
    haveI : Finite {I:J K // absNorm I.val=n} :=
      Finite.of_injective (fun I : {I:J K // absNorm I.val=n} => (⟨I.val.val,I.property⟩ : {I:Ideal (O K) // absNorm I=n})) (fun x y h => Subtype.ext (Subtype.ext (congrArg Subtype.val h)))
    letI := Fintype.ofFinite {I:J K // absNorm I.val=n}
    have he (I:{I:J K // absNorm I.val=n}) : iw K s I.val=(n:ℝ)^(-s) := by simp [iw,I.property]
    simp_rw [he,tsum_fintype,Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,
      fiber_card K n hn,nsmul_eq_mul,nw,if_neg hn,coeff,ENNReal.ofReal_mul (by positivity : 0≤(Nat.card {I:Ideal (O K) // absNorm I=n}:ℝ))]
    norm_cast

theorem enn_total (s:ℝ) :
    (∑' I:J K,ENNReal.ofReal (iw K s I)) = ∑' n:ℕ,ENNReal.ofReal (nw K s n) := by
  rw [←ENNReal.tsum_fiberwise (fun I:J K => ENNReal.ofReal (iw K s I)) (fun I => absNorm I.val)]
  apply tsum_congr
  intro n
  exact enn_fiber K s n

theorem nw_nonneg (s:ℝ) (n:ℕ) : 0≤nw K s n := by
  unfold nw coeff; split_ifs <;> positivity

theorem iw_summable {s:ℝ} (hs:1<s) : Summable (iw K s) := by
  have hh : (∑' I:J K,ENNReal.ofReal (iw K s I))≠⊤ := by
    rw [enn_total,←ENNReal.ofReal_tsum_of_nonneg (nw_nonneg K s) (nw_summable K hs)]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.summable_toReal hh).congr (fun I => ENNReal.toReal_ofReal (iw_nonneg K s I))

theorem iz_eq_nw {s:ℝ} (hs:1<s) : iz K s=∑' n, nw K s n := by
  unfold iz
  have h := enn_total K s
  rw [←ENNReal.ofReal_tsum_of_nonneg (iw_nonneg K s) (iw_summable K hs),
    ←ENNReal.ofReal_tsum_of_nonneg (nw_nonneg K s) (nw_summable K hs)] at h
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg (iw_nonneg K s)), ENNReal.toReal_ofReal (tsum_nonneg (nw_nonneg K s))] using congrArg ENNReal.toReal h

theorem zeta_eq_iz {s:ℝ} (hs:1<s) : dedekindZeta K s=(iz K s:ℂ) := by
  rw [iz_eq_nw K hs,Complex.ofReal_tsum,dedekindZeta,LSeries]
  apply tsum_congr
  intro n
  by_cases hn:n=0
  · simp [hn,LSeries.term_def,nw]
  · rw [LSeries.term_of_ne_zero hn,nw,if_neg hn,Complex.ofReal_mul,
      Real.rpow_neg (by positivity),Complex.ofReal_inv,Complex.ofReal_cpow (by positivity),div_eq_mul_inv]
    simp [coeff]

theorem prime_inj : Function.Injective (fun p:P K => (⟨p.asIdeal,p.ne_bot⟩:J K)) :=
  fun p q h => HeightOneSpectrum.ext (congrArg Subtype.val h)
theorem pw_summable {s:ℝ} (hs:1<s) : Summable (pw K s) :=
  (iw_summable K hs).comp_injective (prime_inj K)
theorem prime_norm_ge_two (p:P K) : 2≤absNorm p.asIdeal := by
  have h0 : absNorm p.asIdeal≠0 := fun h => p.ne_bot (absNorm_eq_zero_iff.mp h)
  have h1 : absNorm p.asIdeal≠1 := fun h => p.isPrime.ne_top (absNorm_eq_one_iff.mp h)
  omega
theorem iw_limit :
    Tendsto (fun s:ℝ => (s-1)*iz K s) (𝓝[>]1) (𝓝 (dedekindZeta_residue K)) := by
  have hh := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1<s := hs
  simp [Function.comp_apply,zeta_eq_iz K hs',Complex.mul_re]
end
#print axioms iw_summable
#print axioms zeta_eq_iz
#print axioms pw_summable
#print axioms iw_limit
end GPT62Cyclic
