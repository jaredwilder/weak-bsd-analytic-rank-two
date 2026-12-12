import RouteJoin
import Lean

open Lean Meta Elab Tactic

-- Try a candidate on the literal target, extract the real residual goals,
-- then restore state. Never discharge a probe with sorry or admit.
elab "route_probe " t:ident : tactic => do
  let st ← saveState
  let result ← try
    evalTactic (← `(tactic| apply $t))
    let gs ← getGoals
    let mut debts : Array String := #[]
    for g in gs do
      let p ← g.withContext do
        return (← ppExpr (← g.getType)).pretty
      debts := debts.push p
    pure (Json.mkObj [("candidate",toJson t.getId.toString),("applied",toJson true),
      ("residual_goals",toJson debts)])
  catch _ =>
    pure (Json.mkObj [("candidate",toJson t.getId.toString),("applied",toJson false)])
  st.restore
  logInfo m!"PROBE_JSON {result.compress}"

-- A real checked theorem is used to close the enclosing demonstration;
-- all probes are observational, not accepted evidence of a complete proof.
example (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hc : BSDRoute.Cont E) (hl : BSDRoute.Lower E) (hu : BSDRoute.Upper E) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  route_probe BSDRoute.assemble
  route_probe BSDRoute.assemble_modularity
  route_probe Rat_weakBSD_of_inputs
  route_probe fc_route_collapses
  route_probe BSDRoute.assemble_witness
  route_probe BSDRoute.decompose
  exact BSDRoute.assemble E hc hl hu
