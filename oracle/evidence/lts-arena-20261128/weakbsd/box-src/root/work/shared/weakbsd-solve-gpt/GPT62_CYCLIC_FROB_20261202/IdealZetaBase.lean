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
  norm_cast
  rw [←add_left_inj 1,←Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n=Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1=Nat.card {I:Ideal (O K) // absNorm I=0} by simp [absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
    ←Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]
end
#print axioms coeff_sum_tendsto
end GPT62Cyclic
