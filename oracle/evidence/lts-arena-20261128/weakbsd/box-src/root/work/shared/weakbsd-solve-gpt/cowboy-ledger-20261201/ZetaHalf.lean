import WholePrime
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
/-! Exact Tate/zeta residue, in the unnormalised elliptic variable s. -/
namespace CowboySymSquare
open Filter Complex
open scoped Topology

theorem zeta_factor_near_one :
    riemannZeta =ᶠ[𝓝[≠] (1:ℂ)] (fun z => (z-1)^(-1:ℤ)*riemannZeta₁ z) := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h : z ≠ 1 := hz
  simpa only [zpow_neg, zpow_one] using riemannZeta_eq_inv_sub_mul h

theorem zeta_meromorphicAt_one : MeromorphicAt riemannZeta 1 := by
  have h : MeromorphicAt (fun z : ℂ => (z-1)^(-1:ℤ)*riemannZeta₁ z) 1 :=
    (show MeromorphicAt (fun z : ℂ => (z-1)^(-1:ℤ)) 1 by fun_prop).mul
      (differentiable_riemannZeta₁.analyticAt 1).meromorphicAt
  exact h.congr zeta_factor_near_one.symm

theorem zeta_order_one : meromorphicOrderAt riemannZeta 1 = (-1:ℤ) := by
  apply (meromorphicOrderAt_eq_int_iff zeta_meromorphicAt_one).mpr
  refine ⟨riemannZeta₁,differentiable_riemannZeta₁.analyticAt 1,by simp,?_⟩
  filter_upwards [zeta_factor_near_one] with z hz
  simpa only [smul_eq_mul] using hz

theorem zeta_log_residue :
    Tendsto (fun z : ℂ => (z-1)*(-logDeriv riemannZeta z)) (𝓝[≠] (1:ℂ)) (𝓝 1) := by
  have h := (Campaign2.log_residue_limit riemannZeta (-1) zeta_meromorphicAt_one zeta_order_one).neg
  simpa only [Int.cast_neg,Int.cast_one,neg_neg,mul_neg] using h

theorem affine_double_right :
    Tendsto (fun t : ℝ => (2*(t:ℂ)-1)) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt (fun t : ℝ => 2*(t:ℂ)-1) 1 := by fun_prop
    have hh := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
    convert hh using 1 <;> norm_num
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 1 < t := ht
    change 2*(t:ℂ)-1 ≠ 1
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith

theorem tate_half_residue :
    Tendsto (fun t : ℝ => ((t:ℂ)-1)*(-logDeriv riemannZeta (2*(t:ℂ)-1)))
      (𝓝[>] (1:ℝ)) (𝓝 (1/2:ℂ)) := by
  have h := (zeta_log_residue.comp affine_double_right).const_mul (1/2:ℂ)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [] with t
  simp only [Function.comp_def]
  ring

#print axioms zeta_meromorphicAt_one
#print axioms zeta_order_one
#print axioms zeta_log_residue
#print axioms tate_half_residue
end CowboySymSquare
