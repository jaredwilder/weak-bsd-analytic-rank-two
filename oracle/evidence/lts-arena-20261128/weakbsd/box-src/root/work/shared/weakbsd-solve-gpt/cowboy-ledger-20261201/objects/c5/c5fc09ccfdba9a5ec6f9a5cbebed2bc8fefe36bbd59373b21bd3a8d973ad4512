import GPT6Step02FullAnalyticBridge
import GPT6CampaignRealAxis
import Mathlib
/-!
SOLVE campaign: normalized elliptic L-function has strictly positive REAL
values on a sufficiently remote right-hand ray. No continuation assumptions.
-/
namespace GPT6Campaign
open Complex Filter
open scoped Topology

theorem elliptic_LSeries_real_at_real
    (E : WeierstrassCurve.Affine ℚ) (t : ℝ) :
    star (E.LSeries (t : ℂ)) = E.LSeries (t : ℂ) := by
  let a : ℕ → ℂ := ((↑) ∘ E.LFunction)
  have hc : ∀ n : ℕ, star (a n) = a n := by
    intro n
    change star ((E.LFunction n : ℂ)) = (E.LFunction n : ℂ)
    simp
  simpa [a, WeierstrassCurve.LSeries] using real_coeff_LSeries_real_axis a hc t

theorem elliptic_LSeries_positive_real_tail
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ B : ℝ, ∀ t : ℝ, B ≤ t →
      (1/2 : ℝ) < (E.LSeries (t : ℂ)).re := by
  let a : ℕ → ℂ := ((↑) ∘ E.LFunction)
  have hs : LSeries.abscissaOfAbsConv a < ⊤ :=
    GPT6WeakBSD.rat_absolute_convergence_finite E
  have ha : a 1 = (1:ℂ) := by
    change (E.LFunction 1 : ℂ) = 1
    rw [GPT6WeakBSD.elliptic_LFunction_coeff_one]
    norm_num
  have htend : Tendsto (fun t : ℝ => E.LSeries (t : ℂ)) atTop (nhds (1 : ℂ)) := by
    have hlim := LSeries.tendsto_atTop hs
    rw [ha] at hlim
    simpa [a, WeierstrassCurve.LSeries] using hlim
  have hev : ∀ᶠ t : ℝ in atTop, (1/2 : ℝ) < (E.LSeries (t : ℂ)).re :=
    htend.eventually ((Complex.isOpen_re_gt (1/2)).mem_nhds (by norm_num))
  exact eventually_atTop.mp hev

theorem elliptic_LSeries_nonzero_real_tail
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ B : ℝ, ∀ t : ℝ, B ≤ t → E.LSeries (t : ℂ) ≠ 0 := by
  rcases elliptic_LSeries_positive_real_tail E with ⟨B,hB⟩
  refine ⟨B, fun t ht hzero => ?_⟩
  have h := hB t ht
  rw [hzero] at h
  norm_num at h

#print axioms elliptic_LSeries_real_at_real
#print axioms elliptic_LSeries_positive_real_tail
#print axioms elliptic_LSeries_nonzero_real_tail
end GPT6Campaign
