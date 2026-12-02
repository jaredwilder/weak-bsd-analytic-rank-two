import PoleRegularization
/-! Genuine Weierstrass addition, derived from uniqueness of the analytic
elliptic ODE after exact removal of the pole. Works for every period pair. -/
namespace GPT62Night
open Complex Filter Set PeriodPair
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
noncomputable abbrev X0 (L : PeriodPair) := L.weierstrassP
noncomputable def Y0 (L : PeriodPair) (z : ℂ) := L.derivWeierstrassP z / 2
noncomputable def rawX (L : PeriodPair) (w z : ℂ) :=
    chordX (X0 L z) (Y0 L z) (X0 L w) (Y0 L w)
noncomputable def rawY (L : PeriodPair) (w z : ℂ) :=
    chordY (X0 L z) (Y0 L z) (X0 L w) (Y0 L w)

theorem cubic (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    Y0 L z^2 = X0 L z^3 + (-L.g₂/4)*X0 L z + (-L.g₃/4) := by
  unfold Y0
  linear_combination L.derivWeierstrassP_sq z hz / 4

theorem raw_ode (L : PeriodPair) {w z : ℂ} (hw : w ∉ L.lattice)
    (hz : z ∉ L.lattice) (hneq : X0 L z ≠ X0 L w) :
    HasDerivAt (rawX L w) (2*rawY L w z) z ∧
    HasDerivAt (rawY L w) (3*(rawX L w z)^2-L.g₂/4) z := by
  have hx : HasDerivAt (X0 L) (2*Y0 L z) z := by
    convert first_ode L hz using 1 <;> try rfl
    unfold Y0; ring
  have hy : HasDerivAt (Y0 L) (3*(X0 L z)^2+(-L.g₂/4)) z := by
    have hh := (second_ode L hz).div_const 2
    convert hh using 1 <;> try rfl
    ring
  have h := chord_ode hneq (cubic L hz) (cubic L hw) hx hy
  refine ⟨h.1,?_⟩
  have hh : HasDerivAt (rawY L w) (3*(rawX L w z)^2+(-L.g₂/4)) z := h.2
  convert hh using 1 <;> try rfl
  ring

theorem good_near (L : PeriodPair) {w z : ℂ}
    (hz : z ∉ L.lattice) (hn : X0 L z ≠ X0 L w) :
    ∀ᶠ t in 𝓝 z, t ∉ L.lattice ∧ X0 L t ≠ X0 L w := by
  have h : ∀ᶠ t in 𝓝 z, t ∉ L.lattice := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  exact h.and ((L.analyticOnNhd_weierstrassP z hz).continuousAt.eventually_ne hn)

theorem raw_second_ode (L : PeriodPair) {w z : ℂ}
    (hw : w ∉ L.lattice) (hz : z ∉ L.lattice) (hn : X0 L z ≠ X0 L w) :
    deriv (deriv (rawX L w)) z = 6*(rawX L w z)^2-L.g₂/2 := by
  have h : deriv (rawX L w) =ᶠ[𝓝 z] fun t => 2*rawY L w t := by
    filter_upwards [good_near L hz hn] with t ht
    exact (raw_ode L hw ht.1 ht.2).1.deriv
  rw [h.deriv_eq]
  have hh := (raw_ode L hw hz hn).2.const_mul 2
  rw [hh.deriv]
  ring

theorem regular_second_ode (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    deriv (deriv (regularChord L (X0 L w) (Y0 L w))) =ᶠ[𝓝 (0:ℂ)]
      fun t => 6*(regularChord L (X0 L w) (Y0 L w) t)^2-L.g₂/2 := by
  let R := regularChord L (X0 L w) (Y0 L w)
  let d := den L (X0 L w)
  have hda : AnalyticAt ℂ d 0 := den_analytic L _
  have hdn := hda.continuousAt.eventually_ne (show d 0 ≠ 0 by simp [d,den_zero])
  have he : deriv (deriv R) =ᶠ[𝓝[≠] (0:ℂ)] fun t => 6*(R t)^2-L.g₂/2 := by
    filter_upwards [near_zero_off_lattice L,hdn.filter_mono nhdsWithin_le_nhds,
      hda.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hd ha hne
    change z ≠ 0 at hne
    have hn : X0 L z ≠ X0 L w := by
      intro h
      have hh : X0 L z-X0 L w=d z/z^2 := by
        unfold d den
        change L.weierstrassP z - L.weierstrassP w = _
        rw [raw_expansion L z]
        field_simp [hne] <;> ring
      rw [h,sub_self] at hh
      exact hd ((div_eq_zero_iff.mp hh.symm).resolve_right (pow_ne_zero _ hne))
    have hr : R =ᶠ[𝓝 z] rawX L w := by
      filter_upwards [ha.continuousAt.eventually_ne hd,continuousAt_id.eventually_ne (show z≠0 from hne)] with t ht ht0
      exact regular_raw_eq L _ _ t ht0 ht
    rw [hr.deriv.deriv_eq,raw_second_ode L hw hz hn,hr.eq_of_nhds]
  have hR : AnalyticAt ℂ R 0 := regular_analytic L _ _
  have hA : AnalyticAt ℂ (fun t => 6*(R t)^2-L.g₂/2) 0 := by fun_prop
  exact analytic_punctured_eq hR.deriv.deriv hA he

theorem shift_analytic (L : PeriodPair) {w z : ℂ} (h : z+w ∉ L.lattice) :
    AnalyticAt ℂ (fun t => X0 L (t+w)) z := by
  have hg : AnalyticAt ℂ (fun t : ℂ => t+w) z := by fun_prop
  have hh : AnalyticAt ℂ L.weierstrassP ((fun t : ℂ => t+w) z) := L.analyticOnNhd_weierstrassP _ h
  exact AnalyticAt.comp (f := fun t : ℂ => t+w) (x := z) hh hg

theorem shift_ode (L : PeriodPair) {w z : ℂ} (h : z+w ∉ L.lattice) :
    deriv (deriv (fun t => X0 L (t+w))) z = 6*(X0 L (z+w))^2-L.g₂/2 := by
  have hnear : ∀ᶠ t in 𝓝 z, t+w ∉ L.lattice := by
    exact ((continuousAt_id.add continuousAt_const).tendsto
      (L.isClosed_lattice.isOpen_compl.mem_nhds h))
  have he : deriv (fun t => X0 L (t+w)) =ᶠ[𝓝 z] fun t => L.derivWeierstrassP (t+w) := by
    filter_upwards [hnear] with t ht
    exact ((first_ode L ht).comp_add_const t w).deriv
  rw [he.deriv_eq]
  exact ((second_ode L h).comp_add_const z w).deriv

theorem raw_shift_germ (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    rawX L w =ᶠ[𝓝[≠] (0:ℂ)] fun z => X0 L (z+w) := by
  let R := regularChord L (X0 L w) (Y0 L w)
  have hR : AnalyticAt ℂ R 0 := regular_analytic L _ _
  have hW : AnalyticAt ℂ (fun z => X0 L (z+w)) 0 := shift_analytic L (by simpa using hw)
  have h0 : R 0=X0 L (0+w) := by unfold R; rw [regular_value,zero_add]
  have h1 : deriv R 0=deriv (fun z => X0 L (z+w)) 0 := by
    unfold R
    rw [(regular_derivative L _ _).deriv,((first_ode L (by simpa using hw : (0:ℂ)+w ∉ L.lattice)).comp_add_const 0 w).deriv,zero_add]
    unfold Y0; ring
  have hode : deriv (deriv (fun z => X0 L (z+w))) =ᶠ[𝓝 (0:ℂ)] fun z => 6*(X0 L (z+w))^2-L.g₂/2 := by
    have hnear : ∀ᶠ t in 𝓝 (0:ℂ), t+w ∉ L.lattice := by
      have h := L.isClosed_lattice.isOpen_compl.mem_nhds hw
      have hcont : ContinuousAt (fun t : ℂ => t+w) 0 := by fun_prop
      have hh : Tendsto (fun t : ℂ => t+w) (𝓝 0) (𝓝 w) := by
        simpa only [zero_add] using hcont.tendsto
      exact hh h
    filter_upwards [hnear] with z hz
    exact shift_ode L hz
  have he := elliptic_second_order_unique hR hW h0 h1 (regular_second_ode L hw) hode
  exact (regular_raw_eventually L _ _).symm.trans (he.filter_mono nhdsWithin_le_nhds)

theorem addition_X (L : PeriodPair) {w z : ℂ} (hw : w ∉ L.lattice)
    (hz : z ∉ L.lattice) (hzw : z+w ∉ L.lattice) (hn : X0 L z≠X0 L w) :
    X0 L (z+w) = rawX L w z := by
  let f : ℂ→ℂ := fun z => rawX L w z-X0 L (z+w)
  have hM : Meromorphic f := by
    unfold f rawX chordX slope Y0
    have hshift : Meromorphic (fun z : ℂ => X0 L (z+w)) := by simpa using L.meromorphic_weierstrassP
    fun_prop
  have hzero : f =ᶠ[𝓝[≠] (0:ℂ)] 0 := by
    filter_upwards [raw_shift_germ L hw] with t ht
    exact sub_eq_zero.mpr ht
  have ha : AnalyticAt ℂ f z := by
    have hX := L.analyticOnNhd_weierstrassP z hz
    have hY := L.analyticOnNhd_derivWeierstrassP z hz
    have hs := shift_analytic L hzw
    unfold f rawX chordX slope Y0
    fun_prop (disch := exact sub_ne_zero.mpr hn)
  exact (sub_eq_zero.mp (meromorphic_identity_zero hM hzero ha)).symm

theorem addition_Y (L : PeriodPair) {w z : ℂ} (hw : w ∉ L.lattice)
    (hz : z ∉ L.lattice) (hzw : z+w ∉ L.lattice) (hn : X0 L z≠X0 L w) :
    Y0 L (z+w) = rawY L w z := by
  have hnear : ∀ᶠ t in 𝓝 z, t+w ∉ L.lattice := by
    exact ((continuousAt_id.add continuousAt_const).tendsto
      (L.isClosed_lattice.isOpen_compl.mem_nhds hzw))
  have he : (fun t => X0 L (t+w)) =ᶠ[𝓝 z] rawX L w := by
    filter_upwards [good_near L hz hn,hnear] with t ht hu
    exact addition_X L hw ht.1 hu ht.2
  have hh := he.deriv_eq
  rw [((first_ode L hzw).comp_add_const z w).deriv,(raw_ode L hw hz hn).1.deriv] at hh
  unfold Y0
  linear_combination hh/2

#print axioms raw_shift_germ
#print axioms addition_X
#print axioms addition_Y
end GPT62Night
