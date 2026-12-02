import EllipticInverseLog
import ExactRankBridge
/-!
SOLVE campaign III: true unweakened whole-BSD target after
the newly proved *unconditional* elliptic Dirichlet inverse
summability and logarithmic coefficient identity.
This file is a REAL full-target proof attempt, not a disguised
implication. Expected to FAIL at the actual modularity and
universal arithmetic/analytic rank comparison.
-/
namespace GPT6Campaign3
set_option maxHeartbeats 60000

theorem frozen_whole_target_after_inverse_bridge :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨I, hI, hInvSummable⟩ :=
    elliptic_dirichlet_inverse_summable_above_five E
  obtain ⟨J, hJ, hLog⟩ :=
    elliptic_log_coefficient_identity_unconditional_above_five
      E (6:ℂ) (by norm_num)
  have hMod : ∃ L : ℂ → ℂ,
      HasseWeil.HasAnalyticContinuation E L := by
    first | exact? | (trace_state; fail "GLOBAL MODULAR CONTINUATION NOT ESTABLISHED")
  obtain ⟨L, hL⟩ := hMod
  have hOrder : analyticOrderAt L 1 =
      Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "CENTRAL ANALYTIC ORDER / MW RANK EQUALITY NOT ESTABLISHED")
  refine ⟨L, hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq,hOrder]
  rfl

#print axioms frozen_whole_target_after_inverse_bridge
end GPT6Campaign3
