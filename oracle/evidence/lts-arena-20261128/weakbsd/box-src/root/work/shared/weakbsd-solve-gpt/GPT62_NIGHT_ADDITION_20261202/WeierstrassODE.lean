import AnalyticODE
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
/-! Global second-order equation for the genuine Mathlib Weierstrass P,
including its critical points. No unproved addition theorem. -/
namespace GPT62Night
open Complex Filter Set PeriodPair
open scoped Topology
set_option maxHeartbeats 10000000

theorem meromorphic_identity_zero {f : ℂ→ℂ} (hf : Meromorphic f) {x z : ℂ}
    (h : f =ᶠ[𝓝[≠] x] 0) (hz : AnalyticAt ℂ f z) : f z = 0 := by
  have hx : meromorphicOrderAt f x = ⊤ := meromorphicOrderAt_eq_top_iff.mpr h
  have hzt : meromorphicOrderAt f z = ⊤ := by
    by_contra hn
    exact (MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (U:=Set.univ) (fun w _ => hf w) isPreconnected_univ (Set.mem_univ z) (Set.mem_univ x) hn) hx
  exact (analytic_punctured_eq hz analyticAt_const (meromorphicOrderAt_eq_top_iff.mp hzt)).eq_of_nhds

theorem near_zero_off_lattice (L : PeriodPair) : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∉ L.lattice := by
  have h : ∀ᶠ z : ℂ in 𝓝 0, z ∈ ((↑L.lattice : Set ℂ) \ {0})ᶜ := L.compl_lattice_sdiff_singleton_mem_nhds 0
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
  change z ∉ (L.lattice : Set ℂ) \ {0} at hz
  exact fun hm => hz ⟨hm,hn⟩

theorem derivative_nonzero_near_pole (L : PeriodPair) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, L.derivWeierstrassP z ≠ 0 := by
  have h : meromorphicOrderAt L.derivWeierstrassP 0 = (-3 : ℤ) := by
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv_eq_sub_one (n := -2) (by norm_num) (L.order_weierstrassP 0 (zero_mem _))
  apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (L.meromorphic_derivWeierstrassP 0)).mp
  rw [h]
  simp

theorem first_ode (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have hh := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rw [L.deriv_weierstrassP] at hh
  exact hh

theorem second_ode_noncritical (L : PeriodPair) {z : ℂ}
    (hz : z ∉ L.lattice) (hn : L.derivWeierstrassP z ≠ 0) :
    deriv L.derivWeierstrassP z = 6*(L.weierstrassP z)^2-L.g₂/2 := by
  have he : (fun t => L.derivWeierstrassP t ^ 2) =ᶠ[𝓝 z]
      fun t => 4*L.weierstrassP t^3-L.g₂*L.weierstrassP t-L.g₃ := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with t ht
    exact L.derivWeierstrassP_sq t ht
  have hd := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
  have hp := first_ode L hz
  have h1 := (hd.pow 2)
  have h2 := (((hp.pow 3).const_mul 4).sub (hp.const_mul L.g₂)).sub_const L.g₃
  have hh := h1.deriv.symm.trans (he.deriv_eq.trans h2.deriv)
  apply (mul_left_cancel₀ hn)
  linear_combination hh / 2

theorem second_ode (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.derivWeierstrassP (6*(L.weierstrassP z)^2-L.g₂/2) z := by
  let f : ℂ→ℂ := fun t => deriv L.derivWeierstrassP t-(6*L.weierstrassP t^2-L.g₂/2)
  have hm : Meromorphic f := by unfold f; fun_prop
  have hzero : f =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [near_zero_off_lattice L,derivative_nonzero_near_pole L] with t ht hn
    change deriv L.derivWeierstrassP t - _ = 0
    rw [second_ode_noncritical L ht hn,sub_self]
  have ha : AnalyticAt ℂ f z := by
    have := L.analyticOnNhd_weierstrassP z hz
    have := L.analyticOnNhd_derivWeierstrassP z hz
    unfold f
    fun_prop
  have hh := meromorphic_identity_zero hm hzero ha
  have he : deriv L.derivWeierstrassP z = 6*(L.weierstrassP z)^2-L.g₂/2 := sub_eq_zero.mp hh
  rw [← he]
  exact (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt

#print axioms meromorphic_identity_zero
#print axioms near_zero_off_lattice
#print axioms second_ode
end GPT62Night
