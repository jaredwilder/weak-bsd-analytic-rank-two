import ActualMellinQuantitativeLower
import UniversalZeroCap
/-!
NEW genuinely rank-relevant sharpened Fricke obstruction:
Given the actual elliptic self-dual Fricke heat equation for any rational
elliptic E at c>=7/4, the root multiplier MUST equal +1, the actual
positive real heat NEVER has a t>1 zero, and ANY Hasse-Weil analytic
continuation provided by the genuine Fricke equation has central
meromorphic order exactly 0. Improves sibling c>=2 rigorously.
Does NOT establish Fricke existence, or rank=0, or any BSD.
-/
namespace GPT6HasseDisk
open FearlessUniversalFricke FearlessSignVariation
open FearlessUniversalMomentBound Complex
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem actual_zero_count_zero_scale_seven_quarters
    (E:WeierstrassCurve ℚ) (c:ℝ)
    (hc:(7/4:ℝ) ≤ c) :
    FearlessSignVariation.zeroCount E c = 0 := by
  haveI : IsEmpty {t:ℝ //1<t ∧ F E c t = 0} := ⟨fun t => by
    have hcpos : 0<c := by linarith
    have htpos : 0<t.val := by linarith [t.property.1]
    have hct : (7/4:ℝ) ≤ c*t.val := by
      nlinarith [mul_nonneg (show 0≤c by linarith)
        (sub_nonneg.mpr (le_of_lt t.property.1))]
    have hp := actual_elliptic_Mellin_heat_strictly_positive_ct_seven_quarters
      E c t.val hcpos htpos hct
    change 0<F E c t.val at hp
    exact (ne_of_gt hp) t.property.2⟩
  unfold FearlessSignVariation.zeroCount
  simp

theorem fricke_multiplier_plus_one_scale_seven_quarters
    (E:WeierstrassCurve ℚ) (c:ℝ)
    (hc:(7/4:ℝ) ≤ c) (ε:ℂ)
    (hFricke: FrickeLaw E c ε) :
    ε=1 := by
  have hcpos : 0<c := by linarith
  have hp : 0<(FearlessUniversalMellin.heat E c 1).re :=
    actual_elliptic_Mellin_heat_strictly_positive_ct_seven_quarters
      E c 1 hcpos (by norm_num) (by simpa using hc)
  have hn : FearlessUniversalMellin.heat E c 1 ≠0 := by
    intro hz
    rw [hz] at hp
    norm_num at hp
  have h := hFricke 1 (by norm_num)
  have heq : FearlessUniversalMellin.heat E c 1 =
    ε * FearlessUniversalMellin.heat E c 1 := by
    simpa [FearlessUniversalFricke.heat] using h
  have hz : (1-ε)*FearlessUniversalMellin.heat E c 1=0 := by
    calc
      _ = FearlessUniversalMellin.heat E c 1 -
          ε*FearlessUniversalMellin.heat E c 1 := by ring
      _ = 0 := sub_eq_zero.mpr heq
  rcases mul_eq_zero.mp hz with hz|hz
  · exact (sub_eq_zero.mp hz).symm
  · exact False.elim (hn hz)

theorem fricke_scale_seven_quarters_central_order_zero
    (E:WeierstrassCurve ℚ) (c:ℝ)
    (hc:(7/4:ℝ) ≤ c) (ε:ℂ)
    (hFricke: FrickeLaw E c ε) :
    ∃ (L:ℂ→ℂ),
      HasseWeil.HasAnalyticContinuation E.toAffine L ∧
      meromorphicOrderAt L 1 = (0:WithTop ℤ) := by
  have hcpos : 0<c := by linarith
  have he : ε=1 := fricke_multiplier_plus_one_scale_seven_quarters
    E c hc ε hFricke
  subst ε
  obtain ⟨L,r,hL,hr,hbound⟩ :=
    FearlessSignVariation.order_le_zero_count E c hcpos
      (1:ℂ) hFricke 0 (by norm_num)
  have hz : FearlessSignVariation.zeroCount E c = 0 :=
    actual_zero_count_zero_scale_seven_quarters E c hc
  rw [hz] at hbound
  have hr0 : r=0 := by omega
  refine ⟨L,hL,?_⟩
  rw [hr,hr0]
  rfl

#print axioms actual_zero_count_zero_scale_seven_quarters
#print axioms fricke_multiplier_plus_one_scale_seven_quarters
#print axioms fricke_scale_seven_quarters_central_order_zero
end GPT6HasseDisk
