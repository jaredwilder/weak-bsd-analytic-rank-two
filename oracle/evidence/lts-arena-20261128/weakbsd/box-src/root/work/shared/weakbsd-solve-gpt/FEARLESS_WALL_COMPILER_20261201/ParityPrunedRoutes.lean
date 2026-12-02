import CrossRoot
import UniversalFrickeSign
/-! Remove the independent scalar-nonzero hypothesis and every
wrong-parity lower moment from the actual universal closing route. -/
namespace FearlessWallRoutes
open FearlessUniversalCloseV3 FearlessUniversalFricke FearlessUniversalRankAttack
open Complex Filter Set MeasureTheory

def FrickeBare : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ (c:ℝ) (ε:ℂ), 0<c ∧ FrickeLaw E c ε

def LowerCompatible : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (c:ℝ) (ε:ℂ),
    0<c → FrickeLaw E c ε →
    ∀ j<Module.finrank ℤ E.toAffine.Point, ε=(-1:ℂ)^j →
      moment E c j=0

theorem scalar_nonzero (E : WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (h:FrickeLaw E c ε) : ε≠0 := by
  have hs := GPT6UniversalHeatTail.actual_fricke_scalar_squares_to_one E c hc ε h
  intro hz
  rw [hz] at hs
  norm_num at hs

theorem fricke_of_bare (h : FrickeBare) : Fricke := by
  intro E hE
  obtain ⟨c,ε,hc,hf⟩ := h E
  exact ⟨c,ε,hc,scalar_nonzero E c hc ε hf,hf⟩

theorem moment_wrong_parity (E : WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (h:FrickeLaw E c ε) (j:ℕ) (hp:ε≠(-1:ℂ)^j) :
    moment E c j=0 := by
  let P := pair E c hc ε (scalar_nonzero E c hc ε h) h
  change (∫ t in Ioi (0:ℝ), Real.log t^j • P.f t)=0
  rw [← FearlessClaudeJet.pair_central_jet P rfl rfl j]
  exact FearlessClaudeJet.forced_parity_jet P rfl rfl rfl rfl j hp

theorem lower_of_compatible (h : LowerCompatible) : Lower := by
  intro E hE c ε hc he hf j hj
  by_cases hp : ε=(-1:ℂ)^j
  · exact h E c ε hc hf j hj hp
  · exact moment_wrong_parity E c hc ε hf j hp

theorem parity_pruned_route (hf:FrickeBare) (hl:LowerCompatible) (hu:Upper) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD :=
  fricke_route (fricke_of_bare hf) (lower_of_compatible hl) hu

#print axioms scalar_nonzero
#print axioms fricke_of_bare
#print axioms moment_wrong_parity
#print axioms lower_of_compatible
#print axioms parity_pruned_route
end FearlessWallRoutes
