import FiniteHeatZeros
/-! Construct a finite polynomial sign separator from a continuous
function's finite zero set and its strictly positive far tail. -/
namespace FearlessSignVariation
open Set Filter MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 10000000

theorem constant_sign (f:ℝ→ℝ) (s:Set ℝ) (hs:s.OrdConnected)
    (hc:ContinuousOn f s) (hn:∀ t∈s,f t≠0) :
    (∀ t∈s,0<f t) ∨ (∀ t∈s,f t<0) := by
  by_cases hp : ∀ t∈s,0<f t
  · exact Or.inl hp
  · right
    push_neg at hp
    obtain ⟨x,hx,hx'⟩ := hp
    intro y hy
    by_contra! hy'
    rcases le_total x y with hxy|hyx
    · obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc hxy
        (hc.mono (hs.out hx hy)) (show (0:ℝ)∈Icc (f x) (f y) from ⟨hx',hy'⟩)
      exact hn z (hs.out hx hy hz) hz0
    · obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc' hyx
        (hc.mono (hs.out hy hx)) (show (0:ℝ)∈Icc (f x) (f y) from ⟨hx',hy'⟩)
      exact hn z (hs.out hy hx hz) hz0

theorem log_sq_strict {x y:ℝ} (hx:1≤x) (hxy:x<y) :
    Real.log x ^ 2 < Real.log y ^ 2 := by
  exact pow_lt_pow_left₀ (Real.log_lt_log (by linarith) hxy)
    (Real.log_nonneg hx) (by decide)

theorem sign_partition (f:ℝ→ℝ) (Z:Finset ℝ) :
    ∀ b:ℝ, 1≤b → ContinuousOn f (Ioi b) →
      (∀ t:ℝ, t∈Z ↔ b<t ∧ f t=0) →
      (∃ T:ℝ, ∀ t>T, 0<f t) →
      ∃ S:Finset ℝ, S⊆Z ∧ ∀ t>b,
        0≤f t * ∏ x ∈ S, (Real.log t^2-Real.log x^2) := by
  classical
  refine Finset.strongInductionOn Z ?_
  intro Z ih
  intro b hb hc hz ht
  by_cases hZ : Z.Nonempty
  · let a := Z.min' hZ
    have haZ : a∈Z := Z.min'_mem hZ
    have hab : b<a := ((hz a).mp haZ).1
    have ha0 : f a=0 := ((hz a).mp haZ).2
    have ha1 : 1≤a := hb.trans hab.le
    have hz' (t:ℝ) : t∈Z.erase a ↔ a<t ∧ f t=0 := by
      constructor
      · intro hm
        exact ⟨Z.min'_lt_of_mem_erase_min' hZ hm, ((hz t).mp (Finset.mem_erase.mp hm).2).2⟩
      · rintro ⟨hat,ht0⟩
        exact Finset.mem_erase.mpr ⟨hat.ne', (hz t).mpr ⟨hab.trans hat,ht0⟩⟩
    obtain ⟨S,hS,hSpos⟩ := ih (Z.erase a) (Finset.erase_ssubset haZ) a ha1
      (hc.mono (Ioi_subset_Ioi hab.le)) hz' ht
    let g := fun t:ℝ => f t * ∏ x ∈ S, (Real.log t^2-Real.log x^2)
    have hgc : ContinuousOn g (Ioo b a) := by
      have hlog : ContinuousOn Real.log (Ioo b a) :=
        Real.continuousOn_log.mono (fun t ht=>by
          have hh : b<t := ht.1
          simp
          linarith)
      exact (hc.mono Ioo_subset_Ioi_self).mul
        (continuousOn_finsetProd S (fun x _=>(hlog.pow 2).sub continuousOn_const))
    have hgn (t:ℝ) (ht:Ioo b a |>.Mem t) : g t≠0 := by
      have hfn : f t≠0 := by
        intro h0
        have htZ := (hz t).mpr ⟨ht.1,h0⟩
        exact (not_le_of_gt ht.2) (Z.min'_le t htZ)
      apply mul_ne_zero hfn
      apply Finset.prod_ne_zero_iff.mpr
      intro x hx
      have hax := (hz' x).mp (hS hx)
      exact sub_ne_zero.mpr (log_sq_strict (hb.trans ht.1.le) (ht.2.trans hax.1)).ne
    rcases constant_sign g (Ioo b a) (convex_Ioo b a).ordConnected hgc hgn with hp|hn
    · refine ⟨S,hS.trans (Finset.erase_subset _ _),fun t htb=>?_⟩
      rcases lt_trichotomy t a with hlt|heq|hgt
      · exact (hp t ⟨htb,hlt⟩).le
      · subst t; simp [ha0]
      · exact hSpos t hgt
    · have haS : a∉S := fun hm=>(Finset.notMem_erase a Z) (hS hm)
      refine ⟨insert a S,Finset.insert_subset_iff.mpr ⟨haZ,hS.trans (Finset.erase_subset _ _)⟩,fun t htb=>?_⟩
      rw [Finset.prod_insert haS,← mul_left_comm]
      change 0 ≤ (Real.log t^2-Real.log a^2)*g t
      rcases lt_trichotomy t a with hlt|heq|hgt
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (log_sq_strict (hb.trans htb.le) hlt).le)
          (hn t ⟨htb,hlt⟩).le
      · subst t; simp
      · exact mul_nonneg (sub_nonneg.mpr (log_sq_strict ha1 hgt).le) (hSpos t hgt)
  · have hZe : Z=∅ := Finset.not_nonempty_iff_eq_empty.mp hZ
    have hn (t:ℝ) (ht:b<t) : f t≠0 := by
      intro h0
      have hm := (hz t).mpr ⟨ht,h0⟩
      simpa [hZe] using hm
    rcases constant_sign f (Ioi b) (convex_Ioi b).ordConnected hc hn with hp|hn'
    · refine ⟨∅,Finset.empty_subset _,fun t htb=>?_⟩
      simpa using (hp t htb).le
    · obtain ⟨T,hT⟩ := ht
      let t := max T b+1
      have htT : T<t := by dsimp [t]; linarith [le_max_left T b]
      have htb : b<t := by dsimp [t]; linarith [le_max_right T b]
      exact False.elim ((not_lt_of_ge (hT t htT).le) (hn' t htb))

#print axioms constant_sign
#print axioms sign_partition
end FearlessSignVariation
