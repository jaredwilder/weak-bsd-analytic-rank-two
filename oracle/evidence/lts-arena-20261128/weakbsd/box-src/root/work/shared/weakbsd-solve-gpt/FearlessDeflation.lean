import Mathlib
/-! Moment deflation on (0,infinity), including the exact boundary terms. -/
namespace FearlessDeflation
open MeasureTheory Filter Set
open scoped Topology

theorem deflate_moment (w W : ℝ → ℝ) (n : ℕ)
    (hW : ∀ x > 0, HasDerivAt W (-w x) x)
    (hw : IntegrableOn (fun x => x^(n+1)*w x) (Ioi 0))
    (hwi : IntegrableOn (fun x => x^n*W x) (Ioi 0))
    (h0 : Tendsto (fun x => x^(n+1)*W x) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hinfty : Tendsto (fun x => x^(n+1)*W x) atTop (𝓝 0)) :
    (∫ x in Ioi (0:ℝ), x^(n+1)*w x) =
      (n+1:ℝ)*(∫ x in Ioi (0:ℝ), x^n*W x) := by
  let u : ℝ → ℝ := fun x => x^(n+1)
  let u' : ℝ → ℝ := fun x => (n+1:ℝ)*x^n
  let v' : ℝ → ℝ := fun x => -w x
  have hu : ∀ x ∈ Ioi (0:ℝ), HasDerivAt u (u' x) x := by
    intro x hx
    simpa [u,u'] using hasDerivAt_pow (n+1) x
  have hv : ∀ x ∈ Ioi (0:ℝ), HasDerivAt W (v' x) x := fun x hx => hW x hx
  have ha : IntegrableOn (u*v') (Ioi (0:ℝ)) := by
    simpa [u,v',Pi.mul_def] using hw.neg
  have hb : IntegrableOn (u'*W) (Ioi (0:ℝ)) := by
    simpa [IntegrableOn,u',Pi.mul_def,mul_assoc] using hwi.const_mul (n+1:ℝ)
  have he := integral_Ioi_mul_deriv_eq_deriv_mul hu hv ha hb h0 hinfty
  simp only [u,u',v',mul_neg,integral_neg,sub_self,zero_sub,mul_assoc,integral_const_mul] at he
  linarith

theorem positive_deflated_moment (w W : ℝ → ℝ) (n : ℕ)
    (hW : ∀ x > 0, HasDerivAt W (-w x) x)
    (hw : IntegrableOn (fun x => x^(n+1)*w x) (Ioi 0))
    (hwi : IntegrableOn (fun x => x^n*W x) (Ioi 0))
    (h0 : Tendsto (fun x => x^(n+1)*W x) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hinfty : Tendsto (fun x => x^(n+1)*W x) atTop (𝓝 0))
    (hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun x => x^n*W x))
    (hs : 0 < (volume.restrict (Ioi (0:ℝ))) (Function.support (fun x => x^n*W x))) :
    0 < ∫ x in Ioi (0:ℝ), x^(n+1)*w x := by
  rw [deflate_moment w W n hW hw hwi h0 hinfty]
  exact mul_pos (by positivity) ((integral_pos_iff_support_of_nonneg_ae hn hwi).mpr hs)

#print axioms deflate_moment
#print axioms positive_deflated_moment
end FearlessDeflation
