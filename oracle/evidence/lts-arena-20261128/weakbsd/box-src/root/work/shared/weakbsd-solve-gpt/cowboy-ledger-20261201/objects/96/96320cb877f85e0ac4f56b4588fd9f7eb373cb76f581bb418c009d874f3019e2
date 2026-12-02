import FearlessDual
import GPTMordellWeilAudit
import Mathlib
/-! Close BSD by a two-sided, coarse dual-scale distortion estimate. -/
namespace FearlessDistortion
open Filter
open scoped Topology

theorem dyadic_order_of_band (F : ℂ → ℂ) (r : ℕ)
    (hf : AnalyticAt ℂ F 1)
    (hb : ∀ᶠ z : ℂ in 𝓝[≠] (1:ℂ),
       (3/4 : ℝ) * 2^r ≤ ‖F z / F (1 + (z-1)/2)‖ ∧
       ‖F z / F (1 + (z-1)/2)‖ ≤ (3/2 : ℝ) * 2^r) :
    analyticOrderAt F 1 = r := by
  cases hm : analyticOrderAt F 1 with
  | top =>
    have hz := analyticOrderAt_eq_top.mp hm
    have hc : ∀ᶠ z in 𝓝[≠] (1:ℂ), False := by
      filter_upwards [hz.filter_mono nhdsWithin_le_nhds, hb] with z hz h
      rw [hz, zero_div, norm_zero] at h
      have hp : (0:ℝ) < (3/4:ℝ)*2^r := by positivity
      exact (not_le_of_gt hp) h.1
    exact False.elim (hc.exists.choose_spec)
  | coe m =>
    have ht := (FearlessScale.dyadic_ratio_limit F m hf hm).norm
    simp only [norm_pow, Complex.norm_ofNat] at ht
    have hlo : (3/4 : ℝ) * 2^r ≤ (2:ℝ)^m :=
      ge_of_tendsto ht (hb.mono fun _ hz => hz.1)
    have hhi : (2:ℝ)^m ≤ (3/2 : ℝ) * 2^r :=
      le_of_tendsto ht (hb.mono fun _ hz => hz.2)
    have hpos : (0:ℝ) < 2^r := by positivity
    have hmr : m = r := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · have hp : (2:ℝ)^(m+1) ≤ 2^r :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ] at hp
        linarith
      · have hp : (2:ℝ)^(r+1) ≤ 2^m :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ] at hp
        linarith
    simpa [hmr]

def DualBand : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L ∧
      ∃ N, ∀ n ≥ N,
      ∀ᶠ z : ℂ in 𝓝[≠] (1:ℂ),
        (3/4:ℝ) * ((FearlessDual.count E.Point (n+1):ℝ) /
            (FearlessDual.count E.Point n:ℝ)) ≤ ‖L z / L (1 + (z-1)/2)‖ ∧
        ‖L z / L (1 + (z-1)/2)‖ ≤
          (3/2:ℝ) * ((FearlessDual.count E.Point (n+1):ℝ) /
            (FearlessDual.count E.Point n:ℝ))

theorem whole_from_dual_band (h : DualBand) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  haveI : Module.Finite ℤ E.Point := OMA.solution E
  obtain ⟨N,hN⟩ := FearlessDual.arithmetic_ratio E.Point
  obtain ⟨L,hL,M,hM⟩ := h E
  have hb := hM (max M N) (le_max_left _ _)
  have he := hN (max M N) (le_max_right _ _)
  have hr := congrArg Complex.re he
  have hre : (FearlessDual.count E.Point (max M N + 1):ℝ) /
      (FearlessDual.count E.Point (max M N):ℝ) =
      (2:ℝ)^(Module.finrank ℤ E.Point) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat] using he
  rw [hre] at hb
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, dyadic_order_of_band L _ (hL.1 1) hb]
  rfl

#print axioms dyadic_order_of_band
#print axioms whole_from_dual_band
end FearlessDistortion
