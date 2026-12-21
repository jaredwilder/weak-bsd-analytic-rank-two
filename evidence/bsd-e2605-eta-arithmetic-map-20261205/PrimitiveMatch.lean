import BaseCoordinates
import ActualDivisibility
import WeierstrassODE
import UnitRotation
namespace BSDArith
open Complex hiding eta
open UpperHalfPlane hiding I
open BSDCM ModularForm EisensteinSeries Filter Set FearlessGeometry
open scoped Topology Manifold ModularForm
noncomputable section
set_option maxHeartbeats 1500000
abbrev s := scale 1 (by decide)
def K : ℂ := (Real.pi:ℂ)*I*d
theorem K_ne : K≠0 := by unfold K; exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero) d_ne
theorem Xr_ode (z:UpperHalfPlane) : HasDerivAt Xr (K*g2 z*Yc z) z := by
  apply (Xr_deriv z).congr_deriv
  unfold K Yc Yr
  rw [Br_eq]
  field_simp [g2_nonzero z,d_ne]
theorem Yc_ode (z:UpperHalfPlane) (hy:Yc z≠0) :
    HasDerivAt Yc (K/2*g2 z*(3*Xr z^2-1)) z := by
  have H := (Yc_analytic z z.im_pos).differentiableAt.hasDerivAt
  have hl : (fun w=>Yc w^2) =ᶠ[nhds (z:ℂ)] (fun w=>Xr w^3-Xr w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    exact Yc_equation ⟨w,hw⟩
  have H2 := (((Xr_ode z).pow 3).sub (Xr_ode z)).congr_of_eventuallyEq hl
  have he := (H.pow 2).unique H2
  apply H.congr_deriv
  apply mul_left_cancel₀ (mul_ne_zero (show (2:ℂ)≠0 by norm_num) hy)
  linear_combination he
theorem uniform_Y_deriv (u:ℂ) (hu:u∉square.lattice) :
    HasDerivAt (Y 1 (by decide)) ((3*X 1 (by decide) u^2-1)/s) u := by
  have H:=((GPT62Night.second_ode square hu).const_mul (s^3)).div_const 2
  apply H.congr_deriv
  have hs : s^4*square.g₂=4 := by simpa using scale_spec 1 (by decide)
  unfold X
  field_simp [scale_ne 1 (by decide)]
  linear_combination -hs
theorem system_unique {f g a b:ℂ→ℂ} {z:ℂ}
    (hf:AnalyticAt ℂ f z) (hg:AnalyticAt ℂ g z)
    (ha:AnalyticAt ℂ a z) (hb:AnalyticAt ℂ b z)
    (h0:f z=0) (h1:g z=0)
    (hF:deriv f =ᶠ[nhds z] a*g) (hG:deriv g =ᶠ[nhds z] b*f) :
    f =ᶠ[nhds z] 0 ∧ g =ᶠ[nhds z] 0 := by
  have hz : ∀ n:ℕ, iteratedDeriv n f z=0 ∧ iteratedDeriv n g z=0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simpa using And.intro h0 h1
      | succ n =>
        constructor
        · rw [iteratedDeriv_succ',(hF.iteratedDeriv n).eq_of_nhds,iteratedDeriv_mul ha.contDiffAt hg.contDiffAt]
          apply Finset.sum_eq_zero
          intro i hi
          rw [(ih (n-i) (by omega)).2,mul_zero]
        · rw [iteratedDeriv_succ',(hG.iteratedDeriv n).eq_of_nhds,iteratedDeriv_mul hb.contDiffAt hf.contDiffAt]
          apply Finset.sum_eq_zero
          intro i hi
          rw [(ih (n-i) (by omega)).1,mul_zero]
  have hfo : analyticOrderAt f z=⊤ := by
    by_contra ht
    obtain ⟨n,hn⟩:=ENat.ne_top_iff_exists.mp ht
    exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp hn.symm).2 (hz n).1
  have hgo : analyticOrderAt g z=⊤ := by
    by_contra ht
    obtain ⟨n,hn⟩:=ENat.ne_top_iff_exists.mp ht
    exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg).mp hn.symm).2 (hz n).2
  exact ⟨analyticOrderAt_eq_top.mp hfo,analyticOrderAt_eq_top.mp hgo⟩
#print axioms Xr_ode
#print axioms Yc_ode
#print axioms uniform_Y_deriv
#print axioms system_unique
end
end BSDArith
