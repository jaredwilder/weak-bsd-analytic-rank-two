import CoreSearch
/-! Independent proof-DAG compiler for mutually incompatible math environments. -/
namespace FearlessPortableDAG
open Lean Meta Elab Tactic FearlessHarness
def targetName : Name := `WeierstrassCurve.Affine.Rat.weakBSD
structure GraphState where
  leaves : Array (Expr × MVarId) := #[]
  expanded : Nat := 0
  reused : Nat := 0
  rejected : Nat := 0
  deriving Inhabited

partial def expand (r : Array Name) (fuel : Nat) (path : Array Expr)
    (st : IO.Ref GraphState) (g : MVarId) : MetaM Unit := g.withContext do
  if ← g.isAssigned then return
  let ty ← instantiateMVars (← g.getType)
  unless !ty.hasFVar && !ty.hasMVar && (← isProp ty) do
    throwError m!"NON_GLOBAL_PROP {ty}"
  let state ← st.get
  for (t, id) in state.leaves do
    if ← isDefEq t ty then
      g.assign (mkMVar id)
      st.modify fun s => {s with reused := s.reused+1}
      logInfo m!"DAG_REUSE {ty}"
      return
  let mut cyclic := false
  for t in path do
    if ← isDefEq t ty then cyclic := true
  if fuel > 0 && !cyclic then
    for n in r do
      let save ← saveState
      let before ← st.get
      try
        unless ← isClean n do throwError "DIRTY_RULE"
        let gs ← g.applyConst n
        for h in gs do
          unless ← h.isAssigned do
            let ht ← instantiateMVars (← h.getType)
            unless !ht.hasMVar && !ht.hasFVar && (← isProp ht) do
              throwError "NON_GLOBAL_RULE_PREMISE"
        st.modify fun s => {s with expanded := s.expanded+1}
        for h in gs do
          expand r (fuel-1) (path.push ty) st h
        logInfo m!"DAG_RULE {n}"
        return
      catch _ =>
        save.restore
        st.set before
  st.modify fun s => {s with leaves := s.leaves.push (ty,g)}
  logInfo m!"DAG_LEAF {ty}"

elab "compile_portable_dag" dst:ident " via " src:ident " using " "[" rs:ident,* "]" : command => do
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
end FearlessPortableDAG
