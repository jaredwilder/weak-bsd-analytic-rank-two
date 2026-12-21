import KernelRoutes
import Lean

open Lean Meta Elab Command

-- Export actual elaborated type, propositional binders, direct dependencies and transitive axiom footprint.
def exportRoute (n : Name) : MetaM Json := do
  let c ← getConstInfo n
  let axs ← Lean.collectAxioms n
  let ps ← forallTelescope c.type fun xs target => do
    let mut out : Array Json := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let t ← inferType x
      if ← isProp t then
        out := out.push (Json.mkObj [("binder", toJson d.userName.toString),
          ("type", toJson (← ppExpr t).pretty)])
    return (out, (← ppExpr target).pretty)
  return Json.mkObj [
    ("name", toJson n.toString), ("type", toJson (← ppExpr c.type).pretty),
    ("premises", toJson ps.1), ("conclusion", toJson ps.2),
    ("axioms", toJson (axs.map Name.toString)),
    ("dependencies", toJson (c.getUsedConstantsAsSet.toList.map Name.toString))]

elab "#route_index " ids:ident* : command => do
  liftTermElabM do
    for i in ids do
      let j ← exportRoute i.getId
      logInfo m!"ROUTE_JSON {j.compress}"

#route_index BSDRoute.order_unique BSDRoute.assemble BSDRoute.decompose BSDRoute.exact_debt BSDRoute.finite_order BSDRoute.assemble_witness Rat_weakBSD_of_inputs Rat_continuation_of_inputs count_bridge_proved LFc_summable GapDLoc.euler_inv_mul_poly GPT6WeakBSD.rat_meromorphic_continuation_finite_central_order
