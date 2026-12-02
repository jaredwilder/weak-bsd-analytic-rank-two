import WeierstrassODE
import ChordODE
/-! Remove the double pole in the chord formula without limits of
infinities. The exact regularized formula has value u and derivative 2v. -/
namespace GPT62Night
open Complex Filter Set PeriodPair
open scoped Topology
set_option maxHeartbeats 10000000
noncomputable abbrev r (L : PeriodPair) := L.weierstrassPExcept 0
noncomputable def s (L : PeriodPair) (z : ℂ) := L.derivWeierstrassPExcept 0 z / 2
noncomputable def den (L : PeriodPair) (u z : ℂ) := 1+z^2*(r L z-u)
noncomputable def num (L : PeriodPair) (u v z : ℂ) :=
    u-3*r L z-2*z*(s L z-v) -
      z^2*((r L z-u)^2+2*(r L z-u)*(r L z+u)) +
      z^4*((s L z-v)^2-(r L z-u)^2*(r L z+u))
noncomputable def regularChord (L : PeriodPair) (u v z : ℂ) :=
    num L u v z / den L u z ^ 2

theorem r_analytic (L : PeriodPair) : AnalyticAt ℂ (r L) 0 :=
  L.analyticAt_weierstrassPExcept 0
theorem s_analytic (L : PeriodPair) : AnalyticAt ℂ (s L) 0 := by
  unfold s
  exact (L.analyticAt_derivWeierstrassPExcept 0).div_const
theorem r_zero (L : PeriodPair) : r L 0=0 := L.weierstrassPExcept_zero 0
theorem s_zero (L : PeriodPair) : s L 0=0 := by simp [s]
theorem r_deriv_zero (L : PeriodPair) : HasDerivAt (r L) 0 0 := by
  have h := (r_analytic L).differentiableAt.hasDerivAt
  rw [show deriv (r L) 0 = 0 by
    change deriv (L.weierstrassPExcept 0) 0=0
    rw [L.deriv_weierstrassPExcept_same,L.derivWeierstrassPExcept_zero_zero]] at h
  exact h
theorem den_zero (L : PeriodPair) (u : ℂ) : den L u 0=1 := by simp [den]
theorem den_analytic (L : PeriodPair) (u : ℂ) : AnalyticAt ℂ (den L u) 0 := by
  have h := r_analytic L
  unfold den
  fun_prop
theorem num_analytic (L : PeriodPair) (u v : ℂ) : AnalyticAt ℂ (num L u v) 0 := by
  have h := r_analytic L
  have hs := s_analytic L
  unfold num
  fun_prop
theorem regular_analytic (L : PeriodPair) (u v : ℂ) : AnalyticAt ℂ (regularChord L u v) 0 := by
  unfold regularChord
  exact (num_analytic L u v).div ((den_analytic L u).pow 2) (by simp [den_zero])
theorem regular_value (L : PeriodPair) (u v : ℂ) : regularChord L u v 0=u := by
  simp [regularChord,num,den,r_zero,s_zero]

theorem regular_derivative (L : PeriodPair) (u v : ℂ) :
    HasDerivAt (regularChord L u v) (2*v) 0 := by
  have hr := r_deriv_zero L
  have hs := (s_analytic L).differentiableAt.hasDerivAt
  have hz : HasDerivAt (fun z : ℂ => z) 1 0 := hasDerivAt_id 0
  have hd : HasDerivAt (den L u) 0 0 := by
    have hh := ((hz.pow 2).mul (hr.sub_const u)).const_add 1
    convert hh using 1 <;> try rfl
    simp
  have ht1 := (hr.const_mul 3).const_sub u
  have ht2 := (hz.const_mul 2).mul (hs.sub_const v)
  have ht3 := (hz.pow 2).mul (((hr.sub_const u).pow 2).add
      (((hr.sub_const u).const_mul 2).mul (hr.add_const u)))
  have ht4 := (hz.pow 4).mul (((hs.sub_const v).pow 2).sub
      (((hr.sub_const u).pow 2).mul (hr.add_const u)))
  have hn : HasDerivAt (num L u v) (2*v) 0 := by
    have hh := ((ht1.sub ht2).sub ht3).add ht4
    convert hh using 1 <;> try rfl
    simp [r_zero,s_zero]
  have hh := hn.div (hd.pow 2) (by simp [den_zero])
  convert hh using 1 <;> try rfl
  simp [den_zero]

theorem raw_expansion (L : PeriodPair) (z : ℂ) :
    L.weierstrassP z = 1/z^2+r L z := by
  have h := L.weierstrassPExcept_def ⟨0,zero_mem _⟩ z
  change r L z = L.weierstrassP z+(1/(0:ℂ)^2-1/(z-0)^2) at h
  simp at h
  linear_combination -h

theorem raw_deriv_expansion (L : PeriodPair) (z : ℂ) :
    L.derivWeierstrassP z/2 = -1/z^3+s L z := by
  have h := L.derivWeierstrassPExcept_def ⟨0,zero_mem _⟩ z
  change L.derivWeierstrassPExcept 0 z = L.derivWeierstrassP z+2/(z-0)^3 at h
  unfold s
  rw [sub_zero] at h
  linear_combination -h/2

theorem regular_raw_eq (L : PeriodPair) (u v z : ℂ) (hz : z≠0) (hd : den L u z≠0) :
    regularChord L u v z = chordX (L.weierstrassP z) (L.derivWeierstrassP z/2) u v := by
  have he : L.weierstrassP z-u = den L u z / z^2 := by
    rw [raw_expansion]
    unfold den
    field_simp [hz] <;> ring
  have hs : L.derivWeierstrassP z/2-v = (-1+z^3*(s L z-v))/z^3 := by
    rw [raw_deriv_expansion]
    field_simp [hz] <;> ring
  unfold chordX slope
  rw [he,hs,raw_expansion]
  unfold regularChord num
  have hd2 : den L u z ^ 2 ≠ 0 := pow_ne_zero _ hd
  field_simp [hz,hd,hd2]
  unfold den
  ring

theorem regular_raw_eventually (L : PeriodPair) (u v : ℂ) :
    regularChord L u v =ᶠ[𝓝[≠] (0:ℂ)]
      fun z => chordX (L.weierstrassP z) (L.derivWeierstrassP z/2) u v := by
  have h := (den_analytic L u).continuousAt.eventually_ne (show den L u 0≠0 by simp [den_zero])
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
  exact regular_raw_eq L u v z hn hz

#print axioms regular_analytic
#print axioms regular_derivative
#print axioms regular_raw_eventually
end GPT62Night
