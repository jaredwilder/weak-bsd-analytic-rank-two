import CoreSearch
import FastNames
/-! Fast named-candidate path. The current import environment is authoritative:
missing names are skipped and every applied theorem is audited again. -/
namespace FearlessHarness
open Lean Meta Elab Tactic

def fastPool : MetaM (Array Candidate) := do
  let env ← getEnv
  let mut out := #[]
  for n in fastNames do
    if let some ci := env.find? n then
      out := out.push ⟨n, shape ci.type, domainTags ci.type⟩
  return out

elab "fast_close" fuel:num budget:num : tactic => do
  let g ← getMainGoal
  let start ← IO.monoMsNow
  let pool ← liftMetaM fastPool
  let stats ← IO.mkRef ({} : Stats)
  let success ← liftMetaM (solve pool fuel.getNat budget.getNat stats true g)
  let s ← stats.get
  logInfo m!"FAST_RECEIPT success={success} pool={pool.size} trials={s.trials} matches={s.matched} rejected={s.rejected} elapsed_ms={(← IO.monoMsNow)-start}"
  if success then replaceMainGoal []
  else throwError "FAST_SEARCH_EXHAUSTED"

elab "fast_probe" n:ident fuel:num budget:num " : " t:term : command => do
  Elab.Command.liftTermElabM do
    let ty ← Elab.Term.elabType t
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    if ty.hasMVar then throwError "UNRESOLVED_PROBE_TYPE"
    let g ← mkFreshExprMVar ty
    let stats ← IO.mkRef ({} : Stats)
    let start ← IO.monoMsNow
    let pool ← fastPool
    let ok ← solve pool fuel.getNat budget.getNat stats true g.mvarId!
    let ss ← stats.get
    logInfo m!"FAST_PROBE {n.getId} success={ok} pool={pool.size} trials={ss.trials} matches={ss.matched} rejected={ss.rejected} elapsed_ms={(← IO.monoMsNow)-start}"
    if ok then
      let val ← instantiateMVars g
      if val.hasMVar then throwError "INCOMPLETE_PROBE_PROOF"
      addDecl (.thmDecl {name:=n.getId, levelParams:=[], type:=ty, value:=val})
      let ax ← Lean.collectAxioms n.getId
      unless ax.all allowedAxiom do
        throwError m!"PROBE_AXIOM_REJECT {n.getId}: {ax}"
      logInfo m!"PROBE_KERNEL_CLEAN {n.getId}: {ax}"
end FearlessHarness
