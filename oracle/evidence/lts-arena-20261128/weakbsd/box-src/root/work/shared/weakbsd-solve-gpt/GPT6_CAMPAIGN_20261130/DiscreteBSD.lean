import MeshProof
import FearlessDual
import GPTMordellWeilAudit
import Mathlib
/-! Full weakBSD equivalent to a deterministic integer-mesh dyadic band.
No arbitrary ultrafilters, exact arithmetic count at finite 2-adic levels.
Still equivalent to unproved BSD, not a proof of it. -/
namespace GPT6CampaignDiscrete
open Filter GPT6CampaignMesh
open scoped Topology

def DiscreteBand : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L ∧
      ∃ (N M : ℕ), ∀ n ≥ N, ∀ k ≥ M,
        (3/4 : ℝ) *
          ((FearlessDual.count E.Point (n+1) : ℝ) /
            (FearlessDual.count E.Point n : ℝ))
          ≤ ‖L (mesh k) / L (1 + (mesh k-1)/2)‖ ∧
        ‖L (mesh k) / L (1 + (mesh k-1)/2)‖
          ≤ (3/2 : ℝ) *
            ((FearlessDual.count E.Point (n+1) : ℝ) /
              (FearlessDual.count E.Point n : ℝ))

theorem discrete_band_iff_full_target :
    DiscreteBand ↔ type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  constructor
  · intro hd E hE
    haveI : Module.Finite ℤ E.Point := OMA.solution E
    obtain ⟨L,hL,N,M,hband⟩ := hd E
    obtain ⟨A,hA⟩ := FearlessDual.arithmetic_ratio E.Point
    let n := max N A
    have han : A ≤ n := le_max_right N A
    have hnn : N ≤ n := le_max_left N A
    have hre : (FearlessDual.count E.Point (n+1) : ℝ) /
        (FearlessDual.count E.Point n : ℝ) =
        (2:ℝ)^(Module.finrank ℤ E.Point) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_pow, Complex.ofReal_ofNat] using hA n han
    have ht : ∃ M : ℕ, ∀ k ≥ M,
          (3/4:ℝ)*2^(Module.finrank ℤ E.Point) ≤
            ‖L (mesh k) / L (1+(mesh k-1)/2)‖ ∧
          ‖L (mesh k) / L (1+(mesh k-1)/2)‖ ≤
            (3/2:ℝ)*2^(Module.finrank ℤ E.Point) := by
      refine ⟨M, ?_⟩
      intro k hk
      have hb := hband n hnn k hk
      rwa [hre] at hb
    exact ⟨L,hL,(mesh_band_iff L _ (hL.1 1)).mpr ht⟩
  · intro h E hE
    haveI : Module.Finite ℤ E.Point := OMA.solution E
    obtain ⟨L,hL,ho⟩ := h E
    obtain ⟨N,hN⟩ := FearlessDual.arithmetic_ratio E.Point
    obtain ⟨M,hM⟩ := (mesh_band_iff L _ (hL.1 1)).mp ho
    refine ⟨L,hL,N,M,?_⟩
    intro n hn k hk
    have hre : (FearlessDual.count E.Point (n+1) : ℝ) /
        (FearlessDual.count E.Point n : ℝ) =
        (2:ℝ)^(Module.finrank ℤ E.Point) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_pow, Complex.ofReal_ofNat] using hN n hn
    rw [hre]
    exact hM k hk

#print axioms discrete_band_iff_full_target
end GPT6CampaignDiscrete
