import FearlessMeromorphic
import Mathlib
/-! An exact, rank-free equivalent of the frozen competition target. -/
namespace FearlessFinal
open Filter
open scoped Topology

def DualBand : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (l : Filter ℂ),
      l.NeBot ∧ l ≤ 𝓝[≠] (1:ℂ) ∧ HasseWeil.HasMeromorphicContinuation E L ∧
      ∃ N, ∀ n ≥ N,
      ∀ᶠ z : ℂ in l,
        (3/4:ℝ) * ((FearlessDual.count E.Point (n+1):ℝ) /
            (FearlessDual.count E.Point n:ℝ)) ≤ ‖L z / L (1 + (z-1)/2)‖ ∧
        ‖L z / L (1 + (z-1)/2)‖ ≤
          (3/2:ℝ) * ((FearlessDual.count E.Point (n+1):ℝ) /
            (FearlessDual.count E.Point n:ℝ))

theorem dual_band_iff_weakBSD : DualBand ↔ type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  constructor
  · intro h E hE
    haveI : Module.Finite ℤ E.Point := OMA.solution E
    obtain ⟨N,hN⟩ := FearlessDual.arithmetic_ratio E.Point
    obtain ⟨L,l,hn,hl,hL,M,hM⟩ := h E
    letI : l.NeBot := hn
    have hb := hM (max M N) (le_max_left _ _)
    have he := hN (max M N) (le_max_right _ _)
    have hre : (FearlessDual.count E.Point (max M N + 1):ℝ) /
        (FearlessDual.count E.Point (max M N):ℝ) =
        (2:ℝ)^(Module.finrank ℤ E.Point) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat] using he
    rw [hre] at hb
    exact ⟨L,hL,(FearlessMeromorphic.meromorphic_band_iff L _ l hl (hL.1 1)).mpr hb⟩
  · intro h E hE
    haveI : Module.Finite ℤ E.Point := OMA.solution E
    obtain ⟨L,hL,ho⟩ := h E
    obtain ⟨N,hN⟩ := FearlessDual.arithmetic_ratio E.Point
    refine ⟨L,𝓝[≠] (1:ℂ),inferInstance,le_rfl,hL,N,fun n hn => ?_⟩
    have he := hN n hn
    have hre : (FearlessDual.count E.Point (n+1):ℝ) /
        (FearlessDual.count E.Point n:ℝ) =
        (2:ℝ)^(Module.finrank ℤ E.Point) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat] using he
    rw [hre]
    exact (FearlessMeromorphic.meromorphic_band_iff L _ _ le_rfl (hL.1 1)).mp ho

#print axioms dual_band_iff_weakBSD
end FearlessFinal
