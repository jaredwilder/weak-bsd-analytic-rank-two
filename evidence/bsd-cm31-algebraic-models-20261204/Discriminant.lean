import CMPeriod
import UniformizationSurj
/-! Genuine arbitrary lattice discriminant nonvanishing via the elliptic ODE. -/
namespace BSDCM
open Complex PeriodPair Filter Set GPT62Night
open scoped Topology
noncomputable section
set_option maxHeartbeats 10000000
noncomputable def poleInvL (L:PeriodPair) (u z : ℂ) : ℂ := by
  classical
  exact
  if z ∈ L.lattice then 0 else (X0 L z-u)⁻¹
theorem poleInvL_zero (L:PeriodPair) (u : ℂ) : poleInvL L u 0=0 := by simp [poleInvL]
theorem poleInvL_period (L:PeriodPair) (u z : ℂ) (l : L.lattice) :
    poleInvL L u (z+l)=poleInvL L u z := by
  have he : z+(l:ℂ)∈L.lattice ↔ z∈L.lattice := by
    constructor
    · intro h
      simpa using sub_mem h l.property
    · intro h
      exact add_mem h l.property
  unfold poleInvL
  rw [he]
  unfold X0
  rw [L.weierstrassP_add_coe]
theorem poleInvL_analytic_zero (L:PeriodPair) (u:ℂ) : AnalyticAt ℂ (poleInvL L u) 0 := by
  have hD := den_analytic L u
  have ha : AnalyticAt ℂ (fun z:ℂ => z^2/den L u z) 0 :=
    (analyticAt_id.pow 2).div hD (by simp [den_zero])
  apply ha.congr
  have h := L.compl_lattice_sdiff_singleton_mem_nhds 0
  filter_upwards [h,hD.continuousAt.eventually_ne (show den L u 0≠0 by simp [den_zero])] with z hz hd
  by_cases h0:z=0
  · subst z
    simp [poleInvL_zero,den_zero]
  · have hnot : z∉L.lattice := by
      intro hh
      exact hz ⟨hh,h0⟩
    rw [poleInvL,if_neg hnot]
    have he : X0 L z-u=den L u z/z^2 := by
      unfold X0
      rw [raw_expansion]
      unfold den
      field_simp [h0] <;> ring
    rw [he,inv_div]
theorem poleInvL_entire (L:PeriodPair) (u:ℂ) (hu:∀ z:ℂ, z∉L.lattice → X0 L z≠u) :
    Differentiable ℂ (poleInvL L u) := by
  intro z
  apply AnalyticAt.differentiableAt
  by_cases hz:z∈L.lattice
  · have hf : AnalyticAt ℂ (fun w:ℂ => w-z) z := by fun_prop
    have hg : AnalyticAt ℂ (poleInvL L u) ((fun w:ℂ => w-z) z) := by simpa using poleInvL_analytic_zero L u
    apply (AnalyticAt.comp (g:=poleInvL L u) (f:=fun w:ℂ => w-z) hg hf).congr
    filter_upwards [] with w
    change poleInvL L u (w-z)=poleInvL L u w
    have hh := poleInvL_period L u (w-z) ⟨z,hz⟩
    simpa using hh.symm
  · have hf : AnalyticAt ℂ (fun w:ℂ => X0 L w-u) z :=
      (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
    apply (hf.inv (sub_ne_zero.mpr (hu z hz))).congr
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    simp [poleInvL,show w∉L.lattice from hw]

theorem wp_surj (L:PeriodPair) (u:ℂ) : ∃ z:ℂ,z∉L.lattice ∧ L.weierstrassP z=u := by
  by_contra! h
  have hf := poleInvL_entire L u h
  have hb : Bornology.IsBounded (Set.range (poleInvL L u)) := by
    exact (IsZLattice.isCompact_range_of_periodic L.lattice _ hf.continuous
      (fun z w hw=>poleInvL_period L u z ⟨w,hw⟩)).isBounded
  obtain ⟨z,hz⟩ := (near_zero_off_lattice L).exists
  have he := hf.apply_eq_apply_of_bounded hb z 0
  rw [poleInvL_zero,poleInvL,if_neg hz] at he
  exact (inv_ne_zero (sub_ne_zero.mpr (h z hz))) he
theorem no_double_root (L:PeriodPair) (e:ℂ) (h2:L.g₂=12*e^2) (h3:L.g₃= -8*e^3) : False := by
  obtain ⟨z,hz,he⟩:=wp_surj L e
  have hs := L.derivWeierstrassP_sq z hz
  rw [he,h2,h3] at hs
  have hd : L.derivWeierstrassP z=0 := by
    have H : L.derivWeierstrassP z^2=0 := by linear_combination hs
    exact (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp H
  have hF : deriv (deriv L.weierstrassP) =ᶠ[nhds z] fun t=>6*(L.weierstrassP t)^2-L.g₂/2 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with t ht
    rw [L.deriv_weierstrassP]
    exact (second_ode L ht).deriv
  have hG : deriv (deriv (fun _ : ℂ=>e)) =ᶠ[nhds z] fun _=>6*e^2-L.g₂/2 := by
    filter_upwards [] with x
    simp [h2]
    <;> ring
  have h := elliptic_second_order_unique (L.analyticOnNhd_weierstrassP z hz) analyticAt_const he
    (by rw [L.deriv_weierstrassP,hd,deriv_const]) hF hG
  let f := fun t=>L.weierstrassP t-e
  have hm : Meromorphic f := by unfold f; fun_prop
  have hz0 : f =ᶠ[𝓝[≠] z] 0 := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with x hx
    exact sub_eq_zero.mpr hx
  have htop : meromorphicOrderAt f z=⊤ := meromorphicOrderAt_eq_top_iff.mpr hz0
  have hn : meromorphicOrderAt f 0≠⊤ := by
    have hW:=L.order_weierstrassP 0 (zero_mem _)
    have hC : MeromorphicAt (fun _:ℂ=>e) 0 := analyticAt_const.meromorphicAt
    have hN : meromorphicOrderAt L.weierstrassP 0 < meromorphicOrderAt (fun _:ℂ=>e) 0 := by
      rw [hW]
      by_cases he0:e=0 <;> simp [he0,meromorphicOrderAt_const] <;> decide
    have hN' : meromorphicOrderAt L.weierstrassP 0 < meromorphicOrderAt (fun _:ℂ=> -e) 0 := by
      change meromorphicOrderAt L.weierstrassP 0 < meromorphicOrderAt (-(fun _:ℂ=>e)) 0; rw [←meromorphicOrderAt_neg (f:=fun _:ℂ=>e)]; exact hN
    have H := meromorphicOrderAt_add_eq_left_of_lt (f₁:=L.weierstrassP) (f₂:=fun _:ℂ=> -e) analyticAt_const.meromorphicAt hN'
    have heq : f = L.weierstrassP + (fun _:ℂ=> -e) := by ext x; simp [f,sub_eq_add_neg]
    rw [heq,H,hW]
    simp
  exact (MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (U:=Set.univ) (fun w _=>hm w) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ z) hn) htop
theorem disc_ne (L:PeriodPair) : L.g₂^3-27*L.g₃^2≠0 := by
  intro h
  by_cases h2:L.g₂=0
  · have h3:L.g₃=0 := by
      have H : L.g₃^2=0 := by rw [h2] at h; linear_combination -h/27
      exact (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp H
    exact no_double_root L 0 (by simp [h2]) (by simp [h3])
  · let e := -3*L.g₃/(2*L.g₂)
    have he2 : L.g₂=12*e^2 := by
      dsimp [e]
      field_simp [h2]
      linear_combination 4*h
    have he3 : L.g₃= -8*e^3 := by
      calc
        _ = -8*e*(L.g₂/12) := by dsimp [e]; field_simp [h2] <;> ring
        _ = _ := by rw [he2]; ring
    exact no_double_root L e he2 he3
#print axioms wp_surj
#print axioms no_double_root
#print axioms disc_ne
end
end BSDCM
