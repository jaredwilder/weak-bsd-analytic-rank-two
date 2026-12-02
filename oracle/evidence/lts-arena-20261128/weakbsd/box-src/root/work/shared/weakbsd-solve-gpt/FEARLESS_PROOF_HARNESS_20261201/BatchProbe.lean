import CleanSearch
open FearlessUniversalCloseV3 FearlessUniversalFricke FearlessUniversalRankAttack
open Complex Filter Set MeasureTheory
set_option maxHeartbeats 0

probe_goal harvest_mw 1 400 :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Module.Finite ℤ E.toAffine.Point

probe_goal harvest_index 1 400 :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    index2 E = 2 ^ Module.finrank ℤ E.toAffine.Point * torsion2 E

probe_goal wall_fricke 1 400 :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ (c:ℝ) (ε:ℂ), 0<c ∧ ε≠0 ∧ FrickeLaw E c ε

probe_goal wall_lower 1 400 :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (c:ℝ) (hc:0<c)
    (ε:ℂ) (he:ε≠0), FrickeLaw E c ε →
    ∀ j<Module.finrank ℤ E.toAffine.Point, moment E c j=0

probe_goal wall_upper 1 400 :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (c:ℝ) (hc:0<c)
    (ε:ℂ) (he:ε≠0), FrickeLaw E c ε →
    moment E c (Module.finrank ℤ E.toAffine.Point)≠0

probe_goal wall_full 2 600 : type_of% @WeierstrassCurve.Affine.Rat.weakBSD
