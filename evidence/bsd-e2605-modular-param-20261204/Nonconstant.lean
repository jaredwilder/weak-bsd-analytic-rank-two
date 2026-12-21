import NormalizedMap
import GlobalProduct
namespace BSDTwist
open Complex FearlessGeometry
noncomputable section
set_option maxHeartbeats 8000000
theorem native_nonzero : ∃ z:UpperHalfPlane, BSDNative.F E z≠0 := by
  by_contra! h
  have he : (cusp2605 : UpperHalfPlane→ℂ)=0 := by
    funext z
    exact h z
  have h1 := cusp_coeff 1
  rw [he,UpperHalfPlane.qExpansion_zero] at h1
  have hn : E.LFunction 1=1 := (BSDExcept.LFunction_mult E).map_one
  rw [hn] at h1
  simp at h1
theorem phi_nonconstant (m:ℂ) (hm:m≠0) :
    ∃ z w:ℂ, 0<z.im ∧ 0<w.im ∧ phi 2605 (by decide) m z≠phi 2605 (by decide) m w := by
  by_contra! h
  set S : Set ℂ := {z:ℂ | 0<z.im}
  have hSo : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hSc : IsPreconnected S := (convex_halfSpace_im_gt 0).isPreconnected
  let f := GPT62Night.logMap 2605 (by decide) m
  let V := fun z:ℂ => scale 2605 (by decide)*m*(qlog E z-qlog E I)
  have hc : ContinuousOn V S := by
    intro z hz
    exact (((qlog_deriv E z hz).sub_const (qlog E I)).const_mul (scale 2605 (by decide)*m)).continuousAt.continuousWithinAt
  have hV : Set.MapsTo V S (square.lattice:Set ℂ) := by
    intro z hz
    have H := h z I hz (by simp)
    change f (qlog E z)=f (qlog E I) at H
    have hzero : f (qlog E z-qlog E I)=0 := by rw [map_sub,H,sub_self]
    exact (point_zero_iff 2605 (by decide) _).mp hzero
  have hd : IsDiscrete (square.lattice:Set ℂ) := by
    apply isDiscrete_iff_discreteTopology.mpr
    change DiscreteTopology square.lattice
    infer_instance
  have hI : I∈S := by show 0<I.im; simp
  have H (z:ℂ) (hz:z∈S) : V z=0 := by
    have hh := hSc.constant_of_mapsTo hd hc hV hz hI
    simpa [V] using hh
  obtain ⟨z,hz⟩:=native_nonzero
  have hder := (((qlog_deriv E z z.im_pos).sub_const (qlog E I)).const_mul (scale 2605 (by decide)*m))
  have hzS : (z:ℂ)∈S := z.im_pos
  have hloc : V =ᶠ[nhds (z:ℂ)] (fun _=>0) := Filter.eventuallyEq_iff_exists_mem.mpr ⟨S,hSo.mem_nhds hzS,H⟩
  have hh : HasDerivAt V 0 (z:ℂ) := (hasDerivAt_const (z:ℂ) (0:ℂ)).congr_of_eventuallyEq hloc
  have he := hder.unique hh
  exact (mul_ne_zero (mul_ne_zero (scale_ne 2605 (by decide)) hm) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hz)) he
#print axioms native_nonzero
#print axioms phi_nonconstant
end
end BSDTwist
namespace BSDTwist
open Complex FearlessGeometry
theorem normalized_nonconstant_map :
    ∃ m:ℂ, m≠0 ∧
      (∀ a b c d:ℤ, a*d-b*c=1 → (217152800:ℤ)∣c → ∀ z:ℂ,0<z.im →
        phi 2605 (by decide) m ((a*z+b)/(c*z+d))=phi 2605 (by decide) m z) ∧
      (∃ z w:ℂ,0<z.im ∧ 0<w.im ∧ phi 2605 (by decide) m z≠phi 2605 (by decide) m w) ∧
      (∀ z:ℂ,0<z.im →
        (∑ b:ZMod 7, phi 2605 (by decide) m ((z+(b.val:ℝ):ℂ)/7)) +
        phi 2605 (by decide) m (7*z)=0) := by
  obtain ⟨m,hm,h⟩:=actual_point_invariant
  exact ⟨m,hm,h,phi_nonconstant m hm,GPT62Night.actual_Hecke7_point_group m⟩
#print axioms normalized_nonconstant_map
end BSDTwist
