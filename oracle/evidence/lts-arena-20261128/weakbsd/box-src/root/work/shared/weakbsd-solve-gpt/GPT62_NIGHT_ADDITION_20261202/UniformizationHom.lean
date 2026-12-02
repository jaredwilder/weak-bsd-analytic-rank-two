import WeierstrassAddition
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
/-! Genuine group homomorphism, with all exceptional pairs discharged by
periodicity, negation, and a generic auxiliary translate. -/
namespace GPT62Night
open Complex Filter Set PeriodPair WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def curve (L : PeriodPair) : WeierstrassCurve ℂ :=
  ⟨0,0,0,-L.g₂/4,-L.g₃/4⟩

theorem point_nonsingular (L : PeriodPair) [(curve L).IsElliptic]
    (z : ℂ) (hz : z ∉ L.lattice) :
    (curve L).toAffine.Nonsingular (X0 L z) (Y0 L z) := by
  apply equation_iff_nonsingular.mp
  apply ((curve L).toAffine.equation_iff _ _).mpr
  simpa [curve] using cubic L hz

noncomputable def point (L : PeriodPair) [(curve L).IsElliptic] (z : ℂ) :
    (curve L).toAffine.Point := by
  classical
  exact if hz:z ∈ L.lattice then 0 else .some _ _ (point_nonsingular L z hz)

theorem point_zero (L : PeriodPair) [(curve L).IsElliptic] (z : ℂ) (hz:z∈L.lattice) :
    point L z=0 := by simp [point,hz]

theorem point_zero_iff (L : PeriodPair) [(curve L).IsElliptic] (z : ℂ) :
    point L z=0 ↔ z∈L.lattice := by
  unfold point
  split_ifs <;> simp_all

theorem point_neg (L : PeriodPair) [(curve L).IsElliptic] (z : ℂ) :
    point L (-z) = -point L z := by
  by_cases hz : z∈L.lattice
  · rw [point_zero L _ (neg_mem hz),point_zero L _ hz,neg_zero]
  · have hn : -z∉L.lattice := by simpa using hz
    unfold point
    rw [dif_neg hn,dif_neg hz,Point.neg_some]
    simp only [Point.some.injEq]
    refine ⟨L.weierstrassP_neg z,?_⟩
    unfold Y0 WeierstrassCurve.Affine.negY
    rw [L.derivWeierstrassP_neg]
    simp [curve]
    ring

theorem point_periodic (L : PeriodPair) [(curve L).IsElliptic] (z : ℂ) (l : L.lattice) :
    point L (z+l)=point L z := by
  have he : z+(l:ℂ)∈L.lattice ↔ z∈L.lattice := by
    constructor
    · intro h
      simpa using sub_mem h l.property
    · intro h
      exact add_mem h l.property
  by_cases hz : z∈L.lattice
  · rw [point_zero L _ (he.mpr hz),point_zero L _ hz]
  · unfold point
    rw [dif_neg (fun h => hz (he.mp h)),dif_neg hz]
    simp only [Point.some.injEq]
    exact ⟨L.weierstrassP_add_coe z l,by unfold Y0; rw [L.derivWeierstrassP_add_coe]⟩

theorem sum_off_lattice (L : PeriodPair) {z w : ℂ} (hn : X0 L z≠X0 L w) :
    z+w∉L.lattice := by
  intro h
  have he := L.weierstrassP_add_coe (-w) ⟨z+w,h⟩
  change L.weierstrassP (-w+(z+w))=L.weierstrassP (-w) at he
  rw [show -w+(z+w)=z by ring,L.weierstrassP_neg] at he
  exact hn he

theorem point_add_generic (L : PeriodPair) [(curve L).IsElliptic] {z w : ℂ}
    (hz : z∉L.lattice) (hw : w∉L.lattice) (hn : X0 L z≠X0 L w) :
    point L (z+w)=point L z+point L w := by
  have hzw := sum_off_lattice L hn
  unfold point
  rw [dif_neg hz,dif_neg hw,dif_neg hzw,Point.add_of_X_ne hn]
  simp only [Point.some.injEq]
  have hs : (curve L).toAffine.slope (X0 L z) (X0 L w) (Y0 L z) (Y0 L w)
      = slope (X0 L z) (Y0 L z) (X0 L w) (Y0 L w) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hn]
    unfold slope
    rw [← neg_div_neg_eq]
  constructor
  · rw [addition_X L hw hz hzw hn]
    unfold rawX chordX WeierstrassCurve.Affine.addX
    rw [hs]
    simp [curve]
  · rw [addition_Y L hw hz hzw hn]
    unfold rawY chordY chordX WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negAddY WeierstrassCurve.Affine.addX WeierstrassCurve.Affine.negY
    rw [hs]
    simp [curve]
    ring

theorem near_pole_ne_const (L : PeriodPair) (u : ℂ) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), X0 L t ≠ u := by
  have hd := (den_analytic L u).continuousAt.eventually_ne (show den L u 0≠0 by simp [den_zero])
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht0
  change t≠0 at ht0
  have he : X0 L t-u = den L u t/t^2 := by
    change L.weierstrassP t-u = _
    rw [raw_expansion L t]
    unfold den
    field_simp [ht0] <;> ring
  exact sub_ne_zero.mp (he ▸ div_ne_zero ht (pow_ne_zero _ ht0))

theorem near_shift_ne_const (L : PeriodPair) (w u : ℂ) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), X0 L (t+w) ≠ u := by
  let f : ℂ→ℂ := fun t => X0 L t-u
  have hf : Meromorphic f := by unfold f; fun_prop
  have h0 : meromorphicOrderAt f 0≠⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf 0)).mpr
      ((near_pole_ne_const L u).mono fun _ h => sub_ne_zero.mpr h)
  have hw : meromorphicOrderAt f w≠⊤ :=
    MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (U:=Set.univ) (fun t _ => hf t) isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _) h0
  have hs : Meromorphic (fun t => f (t+w)) := by simpa using hf
  have he : meromorphicOrderAt (fun t => f (t+w)) 0≠⊤ := by
    rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,zero_add]
    exact hw
  exact ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hs 0)).mp he).mono
    (fun t h => sub_ne_zero.mp h)

theorem point_add (L : PeriodPair) [(curve L).IsElliptic] (z w : ℂ) :
    point L (z+w)=point L z+point L w := by
  by_cases hz : z∈L.lattice
  · rw [add_comm z w,point_zero L z hz,zero_add]
    exact point_periodic L w ⟨z,hz⟩
  by_cases hw : w∈L.lattice
  · rw [point_zero L w hw,add_zero]
    exact point_periodic L z ⟨w,hw⟩
  by_cases hzw : z+w∈L.lattice
  · have h := point_periodic L (-z) ⟨z+w,hzw⟩
    change point L (-z+(z+w))=point L (-z) at h
    rw [show -z+(z+w)=w by ring,point_neg] at h
    rw [point_zero L _ hzw,h,add_neg_cancel]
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
  have e1 := point_add_generic L hw ht h1.symm
  have e2 := point_add_generic L hz h3 h4.symm
  have e3 := point_add_generic L hzw ht h2.symm
  apply add_right_cancel (b:=point L t)
  rw [← e3,add_assoc z w t,e2,e1,add_assoc]

noncomputable def uniformizationHom (L : PeriodPair) [(curve L).IsElliptic] :
    ℂ →+ (curve L).toAffine.Point where
  toFun := point L
  map_zero' := point_zero L 0 (zero_mem _)
  map_add' := point_add L

#print axioms point_add_generic
#print axioms point_add
#print axioms uniformizationHom
#print axioms point_zero_iff
end GPT62Night
