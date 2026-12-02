import UniformizationHom
/-! Generic addition extension on a period lattice; the target group can be
any abelian group. Reuses the proved meromorphic genericity theorem. -/
namespace GPT62Night
open Complex Filter Set PeriodPair
open scoped Topology
set_option maxHeartbeats 10000000
theorem extend_add_of_generic (L : PeriodPair) {G : Type*} [AddCommGroup G]
    (P : ℂ→G) (P0 : ∀ z ∈ L.lattice, P z=0)
    (Pneg : ∀ z, P (-z)=-P z)
    (Pperiod : ∀ (z : ℂ) (l : L.lattice), P (z+l)=P z)
    (Padd : ∀ {z w : ℂ}, z∉L.lattice → w∉L.lattice → X0 L z≠X0 L w →
       P (z+w)=P z+P w) (z w : ℂ) :
    P (z+w)=P z+P w := by
  by_cases hz : z∈L.lattice
  · rw [add_comm z w,P0 z hz,zero_add]
    exact Pperiod w ⟨z,hz⟩
  by_cases hw : w∈L.lattice
  · rw [P0 w hw,add_zero]
    exact Pperiod z ⟨w,hw⟩
  by_cases hzw : z+w∈L.lattice
  · have h := Pperiod (-z) ⟨z+w,hzw⟩
    change P (-z+(z+w))=P (-z) at h
    rw [show -z+(z+w)=w by ring,Pneg] at h
    rw [P0 _ hzw,h,add_neg_cancel]
  have hnear : ∀ᶠ t in 𝓝 (0:ℂ), w+t∉L.lattice := by
    have hc : ContinuousAt (fun t : ℂ => w+t) 0 := by fun_prop
    have h := hc.tendsto (L.isClosed_lattice.isOpen_compl.mem_nhds (show w+0∉L.lattice by simpa using hw))
    exact h
  have hex : ∀ᶠ t in 𝓝[≠] (0:ℂ),
      t∉L.lattice ∧ X0 L t≠X0 L w ∧ X0 L t≠X0 L (z+w) ∧
        w+t∉L.lattice ∧ X0 L (w+t)≠X0 L z := by
    filter_upwards [near_zero_off_lattice L,near_pole_ne_const L (X0 L w),
      near_pole_ne_const L (X0 L (z+w)),hnear.filter_mono nhdsWithin_le_nhds,
      near_shift_ne_const L w (X0 L z)] with t ht h1 h2 h3 h4
    exact ⟨ht,h1,h2,h3,by simpa only [add_comm w t] using h4⟩
  obtain ⟨t,ht,h1,h2,h3,h4⟩ := hex.exists
  have e1 := Padd hw ht h1.symm
  have e2 := Padd hz h3 h4.symm
  have e3 := Padd hzw ht h2.symm
  apply add_right_cancel (b:=P t)
  rw [← e3,add_assoc z w t,e2,e1,add_assoc]


#print axioms extend_add_of_generic
end GPT62Night
