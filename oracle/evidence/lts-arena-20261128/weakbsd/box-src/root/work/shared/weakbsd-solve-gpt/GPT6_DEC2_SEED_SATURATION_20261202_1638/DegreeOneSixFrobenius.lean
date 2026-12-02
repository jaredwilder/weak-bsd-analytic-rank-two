import DegreeOnePrimeBound
namespace BSDDegreeOne
open NumberField Ideal Filter Set IsDedekindDomain GPT62Cyclic
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
variable (F K L M N : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
variable [Field L] [NumberField L] [Field M] [NumberField M] [Field N] [NumberField N]
variable [Algebra F K] [FiniteDimensional F K]
variable [Algebra K L] [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N]
variable [IsScalarTower K L N] [IsScalarTower K M N]
variable [FiniteDimensional K L] [FiniteDimensional K M] [FiniteDimensional K N]
variable [IsGalois K L] [IsGalois K M] [IsGalois K N]

theorem ss_union_le (A B : Set (P K)) {s:ℝ} (hs:1<s) :
    ss K (A ∪ B) s ≤ ss K A s + ss K B s := by
  classical
  unfold ss
  rw [tsum_subtype, tsum_subtype, tsum_subtype,
      ← ((pw_summable K hs).indicator A).tsum_add ((pw_summable K hs).indicator B)]
  apply ((pw_summable K hs).indicator (A ∪ B)).tsum_le_tsum _
    (((pw_summable K hs).indicator A).add ((pw_summable K hs).indicator B))
  intro p
  have hn := pw_nonneg K s p
  by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;> simp [ha,hb,hn]

theorem degree_one_avoidance :
    ¬ ({p:P K | p ∉ splitSet K L 2 ∧ p ∉ splitSet K M 3 ∧ p ∉ highDegree F K}).Finite := by
  classical
  intro hf
  let V : Set (P K) := {p | p ∉ splitSet K L 2 ∧ p ∉ splitSet K M 3 ∧ p ∉ highDegree F K}
  let C : ℝ := (Nat.card V : ℝ) + (Module.finrank F K : ℝ)*ps F 2
  have hbound (s:ℝ) (hs:1<s) : ps K s ≤ ps L s/2 + ps M s/3 + C := by
    have hc := ss_cover K (splitSet K L 2) (splitSet K M 3) (V ∪ highDegree F K)
      (fun p => by
        by_cases h : p ∈ splitSet K L 2
        · exact Or.inl h
        by_cases h' : p ∈ splitSet K M 3
        · exact Or.inr (Or.inl h')
        by_cases h'' : p ∈ highDegree F K
        · exact Or.inr (Or.inr (Or.inr h''))
        exact Or.inr (Or.inr (Or.inl ⟨h,h',h''⟩))) hs
    have hu := ss_union_le K V (highDegree F K) hs
    have h2 := split_packing K L 2 hs
    have h3 := split_packing K M 3 hs
    have hV := finite_ss_bound K V hf hs
    have hd := highDegree_ss_uniform_bound F K hs
    norm_num at h2 h3
    change ps K s ≤ ps L s/2 + ps M s/3 + ((Nat.card V : ℝ) + (Module.finrank F K : ℝ)*ps F 2)
    linarith
  have hlim0 : Tendsto (fun s : ℝ => C / logScale s) (𝓝[>]1) (𝓝 0) :=
    tendsto_const_nhds.div_atTop logScale_tendsto
  have hlim := (((prime_ratio_tendsto L).div_const 2).add
      ((prime_ratio_tendsto M).div_const 3)).add hlim0
  have hle : (1:ℝ) ≤ 1/2+1/3+0 := by
    apply le_of_tendsto_of_tendsto (prime_ratio_tendsto K) hlim
    filter_upwards [self_mem_nhdsWithin,logScale_pos_eventually] with s hs hp
    have h := div_le_div_of_nonneg_right (hbound s hs) hp.le
    rw [add_div,add_div] at h
    convert h using 1 <;> ring
  norm_num at hle

theorem infinitely_degree_one_order_six_frob (hL:Module.finrank K L=2)
    (hM:Module.finrank K M=3) (hN:Module.finrank K N=6) :
    ¬ ({p:P K | p.asIdeal.inertiaDeg (O F)=1 ∧ p.asIdeal.ramificationIdxIn (O N)=1 ∧
        ∃ (q:P N) (g:N ≃ₐ[K] N), q.asIdeal.under (O K)=p.asIdeal ∧
        IsArithFrobAt (O K) g q.asIdeal ∧ orderOf g=6}).Finite := by
  intro hf
  apply degree_one_avoidance F K L M
  apply (((hf.union (finite_ramified K L)).union (finite_ramified K M)).union (finite_ramified K N)).subset
  intro p hp
  by_cases hrL : p.asIdeal.ramificationIdxIn (O L)=1
  · by_cases hrM : p.asIdeal.ramificationIdxIn (O M)=1
    · by_cases hrN : p.asIdeal.ramificationIdxIn (O N)=1
      · have hd1 : p.asIdeal.inertiaDeg (O F)=1 := by
          have hlt : ¬ 2≤p.asIdeal.inertiaDeg (O F) := hp.2.2
          letI : p.asIdeal.IsPrime := p.isPrime
          have hpos := Ideal.inertiaDeg_pos p.asIdeal (O F)
          omega
        have h2 := inertia_degree_prime K L p 2 (by decide) hL hrL hp.1
        have h3 := inertia_degree_prime K M p 3 (by decide) hM hrM hp.2.1
        have h6 := six_inertia K L M N p hN hrN h2 h3
        obtain ⟨q,g,hq,hg,ho⟩ := frob_order_full K N p (h6.trans hN.symm)
        exact Or.inl (Or.inl (Or.inl ⟨hd1,hrN,q,g,hq,hg,ho.trans hN⟩))
      · exact Or.inr hrN
    · exact Or.inl (Or.inr hrM)
  · exact Or.inl (Or.inl (Or.inr hrL))

#print axioms ss_union_le
#print axioms degree_one_avoidance
#print axioms infinitely_degree_one_order_six_frob
end
end BSDDegreeOne
