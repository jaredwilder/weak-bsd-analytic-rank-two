import FearlessMomentCapControls
import FearlessTwoSpectralTests
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R4
/-! Global routes with explicit hypotheses, no admitted rank comparison. -/
namespace FearlessWallRoutes
open FearlessUniversalCloseV3 FearlessUniversalFricke FearlessUniversalRankAttack
open FearlessUniversalCuspBuild
open Complex Filter Set MeasureTheory
def Fricke : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ (c:ℝ) (ε:ℂ), 0<c ∧ ε≠0 ∧ FrickeLaw E c ε

def Lower : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (c:ℝ) (ε:ℂ),
    0<c → ε≠0 → FrickeLaw E c ε →
    ∀ j<Module.finrank ℤ E.toAffine.Point, moment E c j=0

def Upper : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (c:ℝ) (ε:ℂ),
    0<c → ε≠0 → FrickeLaw E c ε →
    moment E c (Module.finrank ℤ E.toAffine.Point)≠0

theorem fricke_route (hf:Fricke) (hl:Lower) (hu:Upper) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨c,ε,hc,he,h⟩ := hf E
  exact rank_law_of_moments E c hc ε he h (hl E c ε hc he h) (hu E c ε hc he h)

theorem fricke_continuation (hf:Fricke) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4.H2 := by
  intro E hE
  obtain ⟨c,ε,hc,he,h⟩ := hf E
  obtain ⟨L,r,hL,hr,_,_,_⟩ := fricke_finite_jets E c hc ε he h
  exact ⟨L,hL.hasMeromorphicContinuation⟩

theorem finite_generation :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4.H1 := by
  intro E hE
  exact mordell_weil_Q E

theorem fricke_comparison (hf:Fricke) (hl:Lower) (hu:Upper) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4.H3 := by
  intro E hE hfinite L hL
  obtain ⟨K,hK,hr⟩ := fricke_route hf hl hu E
  have hh := meromorphicOrderAt_congr (hK.unique hL 1)
  rw [hr] at hh
  exact hh.symm

#print axioms fricke_comparison
#print axioms fricke_route
#print axioms fricke_continuation
#print axioms finite_generation
end FearlessWallRoutes
