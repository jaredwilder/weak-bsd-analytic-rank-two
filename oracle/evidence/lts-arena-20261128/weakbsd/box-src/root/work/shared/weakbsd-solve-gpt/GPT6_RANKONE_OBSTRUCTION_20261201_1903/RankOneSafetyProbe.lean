import RankOneGateHarness
/-!
SECURITY NEGATIVE CONTROL. The target in the unchanged FormalConjectures
repo is syntactically `by sorry`; Lean's theorem constant is a placeholder
and must never count as a proof of itself. Any candidate importing that
constant introduces `sorryAx` and will be rejected by our proof harness.
-/
open Lean Meta Elab Command

elab "audit_original_bsd_negative_control" : command => do
  liftTermElabM do
    let n : Name := `WeierstrassCurve.Affine.Rat.weakBSD
    let ax ← Lean.collectAxioms n
    unless ax.contains `sorryAx do
      throwError "NEGATIVE_CONTROL_CHANGED: original target no longer sorry-backed; independently audit it!"
    logInfo m!"ORIGINAL_TARGET_REJECTED_HAS_SORRYAX {ax}"

audit_original_bsd_negative_control
#print axioms WeierstrassCurve.Affine.Rat.weakBSD
#print axioms gate_control_quotient32
#print axioms gate_control_torsion4
