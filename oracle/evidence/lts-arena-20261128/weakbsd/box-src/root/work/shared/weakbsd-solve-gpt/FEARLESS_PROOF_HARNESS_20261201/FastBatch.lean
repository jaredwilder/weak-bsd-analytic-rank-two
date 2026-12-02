import FearlessMomentCapControls
import FearlessTwoSpectralTests
import FastSearch
open FearlessUniversalCloseV3 FearlessUniversalFricke FearlessUniversalRankAttack
open Complex Filter Set MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 10000

fast_probe harvest_mw 1 150 :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Module.Finite ℤ E.toAffine.Point

fast_probe harvest_index 1 150 :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    index2 E = 2 ^ Module.finrank ℤ E.toAffine.Point * torsion2 E

fast_probe wall_fricke 1 150 :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ (c:ℝ) (ε:ℂ), 0<c ∧ ε≠0 ∧ FrickeLaw E c ε

fast_probe wall_lower 1 150 :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (c:ℝ) (hc:0<c)
    (ε:ℂ) (he:ε≠0), FrickeLaw E c ε →
    ∀ j<Module.finrank ℤ E.toAffine.Point, moment E c j=0

fast_probe wall_upper 1 150 :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (c:ℝ) (hc:0<c)
    (ε:ℂ) (he:ε≠0), FrickeLaw E c ε →
    moment E c (Module.finrank ℤ E.toAffine.Point)≠0

fast_probe wall_full 2 300 : type_of% @WeierstrassCurve.Affine.Rat.weakBSD
