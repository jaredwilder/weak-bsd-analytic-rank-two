import ParityPrunedRoutes
/-! Rule registry is supplied by the caller so new agents can add clean
proof rules without modifying the solver core. -/
namespace FearlessAdaptiveDAG
open Lean Meta Elab Tactic FearlessHarness FearlessWallCompiler FearlessWallDAG

elab "compile_adaptive_dag" dst:ident " via " src:ident " using " "[" rs:ident,* "]" : command => do
  Elab.Command.liftTermElabM do
    let route ← Elab.realizeGlobalConstNoOverloadWithInfo src
    unless ← isClean route do throwError m!"ROUTE_AXIOM_REJECT {route}"
    let mut r := #[]
    for s in rs.getElems do
      let n ← Elab.realizeGlobalConstNoOverloadWithInfo s
      unless ← isClean n do throwError m!"RULE_AXIOM_REJECT {n}"
      r := r.push n
    let ty := (← getConstInfo targetName).type
    let g ← mkFreshExprMVar ty
    let start ← IO.monoMsNow
    let gs ← g.mvarId!.applyConst route
    let st ← IO.mkRef ({} : GraphState)
    for h in gs do expand r 6 #[] st h
    let s ← st.get
    let a ← abstractMVars (← instantiateMVars g)
    unless !a.expr.hasMVar && !a.expr.hasFVar do
      throwError "UNRESOLVED_FREE_VARIABLE"
    for m in a.mvars do
      unless ← isProp (← m.mvarId!.getType) do
        throwError "NONPROP_RESIDUAL"
    let resultTy ← inferType a.expr
    let ok ← forallTelescope resultTy (fun xs body => do
      if xs.size < a.mvars.size then return false
      let tail ← mkForallFVars (xs.extract a.mvars.size xs.size) body
      isDefEq tail ty)
    unless ok do throwError "RESIDUAL_TARGET_MISMATCH"
    addDecl (.thmDecl {name:=dst.getId, levelParams:=a.paramNames.toList, type:=resultTy, value:=a.expr})
    let ax ← Lean.collectAxioms dst.getId
    unless ax.all allowedAxiom do throwError m!"RESIDUAL_AXIOM_REJECT {ax}"
    logInfo m!"ADAPTIVE_COMPILED {dst.getId} expanded={s.expanded} reused={s.reused} leaves={a.mvars.size} elapsed_ms={(← IO.monoMsNow)-start}"
    logInfo m!"ADAPTIVE_TYPE {resultTy}"
    logInfo m!"ADAPTIVE_AXIOMS {ax}"
    if a.mvars.isEmpty then logInfo "FULL_TARGET_CANDIDATE_PRESENT"
end FearlessAdaptiveDAG
