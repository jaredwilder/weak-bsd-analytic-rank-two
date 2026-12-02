import E2605HeightGap
import TunnellExactSolutionCard
/-! Exact scalar close through the actual canonical height.
No numerical proximity is accepted without the genuine height identity. -/
open FearlessSquarefreeAnalytic FearlessHeight
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem E2605_height_identity_strike :
    FearlessExplicitClose.H 1 = 0 := by
  obtain ⟨P,c,hc,hGZ,hsmall⟩ :
      ∃ (P:(W 2605).toAffine.Point) (c:ℝ), 0<c ∧
        FearlessExplicitClose.H 1=c*canonicalHeight (W 2605).toAffine P ∧
        FearlessExplicitClose.H 1≤c/10^46 := by
    tree_close 5 300
  exact E2605_first_moment_of_height_gap P c hc hGZ hsmall
audit_clean E2605_height_identity_strike
