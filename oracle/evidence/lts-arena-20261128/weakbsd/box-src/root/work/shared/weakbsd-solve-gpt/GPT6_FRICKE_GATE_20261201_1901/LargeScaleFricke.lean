import ZeroCountSharp2
import UniversalZeroCap
import FearlessUniversalCloseV3
/-!
Direct strike on the full universal Hasse-Weil weak-BSD analytic layer.
For every genuine rational elliptic E, with true Hasse-Weil heat,
any self-dual Fricke equation at scale c>=2 FORCES its multiplier
to be +1 and the central meromorphic order to be exactly 0.
The fundamental input is true all-E infinite Fourier heat positivity
at c*t>=2, not an arbitrary assumed continuation or rank law.

NO global Fricke existence assumption is discharged here.
This result prevents an invalid high-c sign convention from
being smuggled into a universal BSD proof.
-/
namespace GPT6FrickeGate
open FearlessUniversalFricke FearlessSignVariation
open FearlessUniversalMomentBound GPT6SharpHeat
open Complex

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

theorem fricke_multiplier_forced_plus_one
    (E : WeierstrassCurve ℚ) (c : ℝ) (hc : 2 ≤ c) (ε : ℂ)
    (hFricke : FrickeLaw E c ε) :
    ε = 1 := by
  have hcpos : 0 < c := by linarith
  have hp : 0 < (FearlessUniversalMellin.heat E c 1).re :=
    GPT6SharpHeat.every_rational_elliptic_complex_heat_positive_ct_two
      E c 1 hcpos (by norm_num) (by simpa using hc)
  have hn : FearlessUniversalMellin.heat E c 1 ≠ 0 := by
    intro hz
    rw [hz] at hp
    norm_num at hp
  have h := hFricke 1 (by norm_num)
  have heq : FearlessUniversalMellin.heat E c 1 =
      ε * FearlessUniversalMellin.heat E c 1 := by
    simpa [FearlessUniversalFricke.heat] using h
  have hz : (1-ε)*FearlessUniversalMellin.heat E c 1 = 0 := by
    calc
      (1-ε)*FearlessUniversalMellin.heat E c 1 =
        FearlessUniversalMellin.heat E c 1 -
          ε*FearlessUniversalMellin.heat E c 1 := by ring
      _ = 0 := sub_eq_zero.mpr heq
  rcases mul_eq_zero.mp hz with hz|hz
  · exact (sub_eq_zero.mp hz).symm
  · exact False.elim (hn hz)

theorem fricke_large_scale_central_order_zero
    (E : WeierstrassCurve ℚ) (c : ℝ) (hc : 2 ≤ c) (ε : ℂ)
    (hFricke : FrickeLaw E c ε) :
    ∃ (L : ℂ → ℂ),
      HasseWeil.HasAnalyticContinuation E.toAffine L ∧
      meromorphicOrderAt L 1 = (0 : WithTop ℤ) := by
  have hcpos : 0 < c := by linarith
  have he : ε = 1 := fricke_multiplier_forced_plus_one E c hc ε hFricke
  subst ε
  obtain ⟨L,r,hL,hr,hbound⟩ :=
    FearlessSignVariation.order_le_zero_count E c hcpos
      (1:ℂ) hFricke 0 (by norm_num)
  have hz : FearlessSignVariation.zeroCount E c = 0 :=
    GPT6SharpHeat.zero_count_eq_zero_of_scale_ge_two E c hc
  rw [hz] at hbound
  have hr0 : r = 0 := by omega
  refine ⟨L,hL,?_⟩
  rw [hr,hr0]
  rfl

theorem fricke_at_scale_two_forces_rankzero_analytic
    (E : WeierstrassCurve ℚ) (c : ℝ) (ε : ℂ)
    (hc : 2 ≤ c) (hFricke : FrickeLaw E c ε) :
    ε = 1 ∧ ∃ L : ℂ → ℂ,
      HasseWeil.HasAnalyticContinuation E.toAffine L ∧
      meromorphicOrderAt L 1 = (0 : WithTop ℤ) := by
  exact ⟨fricke_multiplier_forced_plus_one E c hc ε hFricke,
    fricke_large_scale_central_order_zero E c hc ε hFricke⟩

#print axioms fricke_multiplier_forced_plus_one
#print axioms fricke_large_scale_central_order_zero
#print axioms fricke_at_scale_two_forces_rankzero_analytic
end GPT6FrickeGate
