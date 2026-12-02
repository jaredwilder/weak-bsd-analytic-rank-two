import E2605GeometricRelease
/-! Genuine focused closing attempt. The constructed analytic CM sum
must descend to a rational point with a height identity and a certified
smallness bound. A failed strike must not be imported as a proof. -/
open FearlessGeometry FearlessHeight FearlessSquarefreeAnalytic
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem geometric_first_moment_strike : FearlessExplicitClose.H 1=0 := by
  obtain ⟨m,hm,P,htrace⟩ :
      ∃ (m:ℂ), m≠0 ∧ ∃ P:(W 2605).toAffine.Point,
        rationalMap P = cmSum m := by
    tree_close 5 400
  obtain ⟨c,hc,hheight⟩ :
      ∃ c:ℝ,0<c ∧ FearlessExplicitClose.H 1 =
        c*canonicalHeight (W 2605).toAffine P := by
    tree_close 5 400
  have hsmall : FearlessExplicitClose.H 1≤c/10^46 := by
    tree_close 5 400
  exact E2605_first_moment_of_height_gap P c hc hheight hsmall

audit_clean geometric_first_moment_strike
