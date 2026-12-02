import WallRoutes
import FastSearch
/-! Compile a closing theorem into a kernel-checked residual theorem.
Only propositional global residuals are permitted. A failed search is
never accepted as an axiom. -/
namespace FearlessWallCompiler
open Lean Meta Elab Tactic FearlessHarness

def targetName : Name := `WeierstrassCurve.Affine.Rat.weakBSD

elab "compile_wall_route" dst:ident " via " src:ident : command => do
  Elab.Command.liftTermElabM do
    let route ← Elab.realizeGlobalConstNoOverloadWithInfo src
    unless ← isClean route do
      throwError m!"ROUTE_AXIOM_REJECT {route}"
    let ty := (← getConstInfo targetName).type
    let g ← mkFreshExprMVar ty
    let start ← IO.monoMsNow
    let goals ← g.mvarId!.applyConst route
    let base ← fastPool
    let extra := #[`FearlessWallRoutes.finite_generation]
    let extraPool ← extra.mapM fun n => do
      let ci ← getConstInfo n
      return (⟨n, shape ci.type, domainTags ci.type⟩ : Candidate)
    let pool := extraPool ++ base
    let stats ← IO.mkRef ({} : Stats)
    let mut discharged : Nat := 0
    for goal in goals do
      if ← goal.isAssigned then
        discharged := discharged+1
      else
        let st ← saveState
        let ok ← solve pool 1 200 stats true goal
        if ok then
          discharged := discharged+1
          logInfo m!"WALL_DISCHARGED {← goal.getType}"
        else
          st.restore
    let val ← instantiateMVars g
    let a ← abstractMVars val
    let n := a.mvars.size
    unless !a.expr.hasMVar && !a.expr.hasFVar do
      throwError "UNRESOLVED_FREE_VARIABLE"
    for m in a.mvars do
      let mt ← instantiateMVars (← m.mvarId!.getType)
      unless ← isProp mt do
        throwError m!"NONPROP_RESIDUAL {mt}"
      logInfo m!"WALL_REMAINING {mt}"
    let resultTy ← inferType a.expr
    let check ← forallTelescope resultTy (fun xs body => do
      -- The actual target is itself a forall, so reconstruct after
      -- the residual prefix rather than comparing just the final body.
      if xs.size < n then return false
      let tail ← mkForallFVars (xs.extract n xs.size) body
      isDefEq tail ty)
    unless check do throwError "RESIDUAL_TARGET_MISMATCH"
    addDecl (.thmDecl {name:=dst.getId, levelParams := a.paramNames.toList, type := resultTy, value := a.expr})
    let ax ← Lean.collectAxioms dst.getId
    unless ax.all allowedAxiom do throwError m!"RESIDUAL_AXIOM_REJECT {ax}"
    let ss ← stats.get
    logInfo m!"WALL_COMPILED {dst.getId} original={goals.length} discharged={discharged} residual={n} trials={ss.trials} elapsed_ms={(← IO.monoMsNow) - start}"
    logInfo m!"WALL_TYPE {resultTy}"
    logInfo m!"WALL_AXIOMS {ax}"
    if n == 0 then logInfo "FULL_TARGET_CANDIDATE_PRESENT"
end FearlessWallCompiler
