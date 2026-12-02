import SplitPacking
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
open scoped Topology
noncomputable section
set_option maxHeartbeats 600000
variable (K L M : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
variable [Field M] [NumberField M] [Algebra (O K) (O L)] [Algebra (O K) (O M)]
theorem finite_ss_bound (T : Set (P K)) (hT : T.Finite) {s : ℝ} (hs : 1 < s) :
    ss K T s ≤ (Nat.card T : ℝ) := by
  letI := hT.fintype
  unfold ss
  rw [tsum_fintype, Nat.card_eq_fintype_card]
  calc
    ∑ p : T, pw K s p.val ≤ ∑ _p : T, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      unfold pw
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · exact_mod_cast (show 1 ≤ absNorm p.val.asIdeal from (by omega : 1 ≤ 2).trans (prime_norm_ge_two K p.val))
      · linarith
    _ = _ := by simp
theorem ss_cover (T U V : Set (P K)) (h : ∀ p : P K, p ∈ T ∨ p ∈ U ∨ p ∈ V)
    {s : ℝ} (hs : 1 < s) : ps K s ≤ ss K T s + ss K U s + ss K V s := by
  unfold ss ps
  rw [tsum_subtype, tsum_subtype, tsum_subtype,
    ← ((pw_summable K hs).indicator T).tsum_add ((pw_summable K hs).indicator U),
    ← (((pw_summable K hs).indicator T).add ((pw_summable K hs).indicator U)).tsum_add
      ((pw_summable K hs).indicator V)]
  apply (pw_summable K hs).tsum_le_tsum _ 
    ((((pw_summable K hs).indicator T).add ((pw_summable K hs).indicator U)).add
      ((pw_summable K hs).indicator V))
  intro p
  have hn := pw_nonneg K s p
  rcases h p with ht | hu | hv
  · rw [indicator_of_mem ht]
    have h1 : 0 ≤ U.indicator (pw K s) p := by
      by_cases hh : p ∈ U <;> simp [hh, hn]
    have h2 : 0 ≤ V.indicator (pw K s) p := by
      by_cases hh : p ∈ V <;> simp [hh, hn]
    linarith
  · rw [indicator_of_mem hu]
    have h1 : 0 ≤ T.indicator (pw K s) p := by
      by_cases hh : p ∈ T <;> simp [hh, hn]
    have h2 : 0 ≤ V.indicator (pw K s) p := by
      by_cases hh : p ∈ V <;> simp [hh, hn]
    linarith
  · rw [indicator_of_mem hv]
    have h1 : 0 ≤ T.indicator (pw K s) p := by
      by_cases hh : p ∈ T <;> simp [hh, hn]
    have h2 : 0 ≤ U.indicator (pw K s) p := by
      by_cases hh : p ∈ U <;> simp [hh, hn]
    linarith
theorem simultaneous_avoidance :
    ¬ ({p : P K | p ∉ splitSet K L 2 ∧ p ∉ splitSet K M 3}).Finite := by
  intro hf
  let V : Set (P K) := {p | p ∉ splitSet K L 2 ∧ p ∉ splitSet K M 3}
  have hbound (s : ℝ) (hs : 1 < s) :
      ps K s ≤ ps L s / 2 + ps M s / 3 + (Nat.card V : ℝ) := by
    have hc := ss_cover K (splitSet K L 2) (splitSet K M 3) V
      (fun p => by by_cases h : p ∈ splitSet K L 2; exact Or.inl h
                   by_cases h' : p ∈ splitSet K M 3; exact Or.inr (Or.inl h')
                   exact Or.inr (Or.inr ⟨h,h'⟩)) hs
    have h2 := split_packing K L 2 hs
    have h3 := split_packing K M 3 hs
    have hV := finite_ss_bound K V hf hs
    norm_num at h2 h3
    linarith
  have hlim0 : Tendsto (fun s : ℝ => (Nat.card V : ℝ) / logScale s)
      (𝓝[>]1) (𝓝 0) := tendsto_const_nhds.div_atTop logScale_tendsto
  have hlim := (((prime_ratio_tendsto L).div_const 2).add
      ((prime_ratio_tendsto M).div_const 3)).add hlim0
  have hle : (1 : ℝ) ≤ 1 / 2 + 1 / 3 + 0 := by
    apply le_of_tendsto_of_tendsto (prime_ratio_tendsto K) hlim
    filter_upwards [self_mem_nhdsWithin,logScale_pos_eventually] with s hs hp
    have h := div_le_div_of_nonneg_right (hbound s hs) hp.le
    rw [add_div, add_div] at h
    convert h using 1 <;> ring
  norm_num at hle
end
#print axioms simultaneous_avoidance
end GPT62Cyclic
