import FearlessMomentCapControls
import FearlessTwoSpectralTests
import Lean
/-! Bounded, axiom-audited search over the actual collaborative environment.
The conjecture itself is never an admissible proof dependency. -/
open Lean Meta Elab Tactic

namespace FearlessHarness

def allowedAxiom (n : Name) : Bool :=
  n == `propext || n == `Classical.choice || n == `Quot.sound

def relevant (n : Name) : Bool :=
  let s := n.toString
  (["Fearless", "GPT", "BSDResearch", "Campaign", "Cowboy", "E13",
    "HasseWeil", "WeierstrassCurve", "OMA", "B1"].any fun p => s.startsWith p) &&
  !s.startsWith "FearlessHarness" && !s.startsWith "_private"

def isClean (n : Name) : MetaM Bool := do
  return (← Lean.collectAxioms n).all allowedAxiom

def candidates : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for (n, ci) in env.constants.toList do
    if relevant n then
      if let .thmInfo _ := ci then
        out := out.push n
  return out.qsort Name.quickLt

structure Candidate where
  name : Name
  head : Option Name
  tags : Array Name
  deriving Inhabited

def shape (e : Expr) : Option Name :=
  e.getForallBody.consumeMData.getAppFn.constName?

def domainTags (e : Expr) : Array Name :=
  e.getForallBody.getUsedConstants.filter fun n =>
    let s := n.toString
    ["Fearless", "GPT", "BSDResearch", "Campaign", "Cowboy", "E13",
     "HasseWeil", "WeierstrassCurve", "OMA", "B1", "meromorphicOrderAt",
     "analyticOrderAt", "LSeriesSummable", "Module.finrank"].any fun p => s.startsWith p

def makePool : MetaM (Array Candidate) := do
  let ns ← candidates
  ns.mapM fun n => do
    let ci ← getConstInfo n
    return ⟨n, shape ci.type, domainTags ci.type⟩

structure Stats where
  trials : Nat := 0
  rejected : Nat := 0
  nodes : Nat := 0
  matched : Nat := 0
  deriving Inhabited

/-- Bounded proof search, with a syntactic conclusion index. The index is
a heuristic, never a proof of absence. Failed branches restore the full
metavariable state. The axiom audit is independent of the heuristic. -/
partial def solve (pool : Array Candidate) (fuel : Nat) (budget : Nat)
    (stats : IO.Ref Stats) (indexed : Bool) (g : MVarId) : MetaM Bool := g.withContext do
  if ← g.isAssigned then return true
  if ← g.assumptionCore then return true
  if fuel == 0 then return false
  if (← stats.get).trials ≥ budget then return false
  stats.modify fun s => {s with nodes := s.nodes+1}
  let ty ← g.getType
  if ty.isForall then
    let st ← saveState
    try
      let (_, g') ← g.intro1P
      if ← solve pool fuel budget stats indexed g' then return true
    catch _ => pure ()
    st.restore
  let hd := shape ty
  let tags := domainTags ty
  let filtered := if indexed then pool.filter (fun c => c.head == hd || c.head.isNone) else pool
  let score (c : Candidate) : Nat := (c.tags.filter (fun n => tags.contains n)).size
  let ordered := filtered.qsort fun a b => score a > score b
  for c in ordered do
    if (← stats.get).trials ≥ budget then break
    stats.modify fun s => {s with trials := s.trials+1}
    let st ← saveState
    try
      let gs ← g.applyConst c.name
      stats.modify fun s => {s with matched := s.matched+1}
      if !(← isClean c.name) then
        stats.modify fun s => {s with rejected := s.rejected+1}
      else if gs.length ≤ 4 then
        let mut ok := true
        for g' in gs do
          if !(← solve pool (fuel-1) budget stats indexed g') then
            ok := false
            break
        if ok then
          logInfo m!"CLEAN_DEPENDENCY {c.name}"
          return true
    catch _ => pure ()
    st.restore
  return false

def runSearch (fuel budget : Nat) (indexed : Bool) : TacticM Unit := do
  let g ← getMainGoal
  let start ← IO.monoMsNow
  let pool ← liftMetaM makePool
  let stats ← IO.mkRef ({} : Stats)
  let success ← liftMetaM (solve pool fuel budget stats indexed g)
  let s ← stats.get
  let elapsed := (← IO.monoMsNow) - start
  logInfo m!"SEARCH_RECEIPT success={success} indexed={indexed} pool={pool.size} trials={s.trials} matches={s.matched} rejected={s.rejected} nodes={s.nodes} elapsed_ms={elapsed}"
  if success then replaceMainGoal []
  else throwError "CLEAN_SEARCH_EXHAUSTED (bounded search, not an impossibility theorem)"

elab "clean_close" fuel:num budget:num : tactic =>
  runSearch fuel.getNat budget.getNat true

elab "clean_close_scan" fuel:num budget:num : tactic =>
  runSearch fuel.getNat budget.getNat false

elab "audit_clean" n:ident : command => do
  Elab.Command.liftTermElabM do
    let name ← Elab.realizeGlobalConstNoOverloadWithInfo n
    let ax ← Lean.collectAxioms name
    unless ax.all allowedAxiom do
      throwError m!"AXIOM_REJECT {name}: {ax}"
    logInfo m!"AXIOM_PASS {name}: {ax}"

elab "audit_full_bsd" n:ident : command => do
  Elab.Command.liftTermElabM do
    let name ← Elab.realizeGlobalConstNoOverloadWithInfo n
    let ty := (← getConstInfo name).type
    let target := (← getConstInfo `WeierstrassCurve.Affine.Rat.weakBSD).type
    unless ← isDefEq ty target do
      throwError "TARGET_MISMATCH"
    let ax ← Lean.collectAxioms name
    unless ax.all allowedAxiom do
      throwError m!"AXIOM_REJECT {name}: {ax}"
    logInfo m!"FULL_TARGET_ACCEPT {name}: {ax}"

/-- A batch probe never introduces a placeholder theorem on a miss.
Only a complete proof is installed, and its transitive axioms are checked. -/
elab "probe_goal" n:ident fuel:num budget:num " : " t:term : command => do
  Elab.Command.liftTermElabM do
    let ty ← Elab.Term.elabType t
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    if ty.hasMVar then throwError "UNRESOLVED_PROBE_TYPE"
    let g ← mkFreshExprMVar ty
    let stats ← IO.mkRef ({} : Stats)
    let start ← IO.monoMsNow
    let pool ← makePool
    let ok ← solve pool fuel.getNat budget.getNat stats true g.mvarId!
    let ss ← stats.get
    logInfo m!"PROBE_RECEIPT {n.getId} success={ok} trials={ss.trials} matches={ss.matched} rejected={ss.rejected} elapsed_ms={(← IO.monoMsNow)-start}"
    if ok then
      let val ← instantiateMVars g
      if val.hasMVar then throwError "INCOMPLETE_PROBE_PROOF"
      addDecl (.thmDecl {name:=n.getId, levelParams:=[], type:=ty, value:=val})
      let ax ← Lean.collectAxioms n.getId
      unless ax.all allowedAxiom do
        throwError m!"PROBE_AXIOM_REJECT {n.getId}: {ax}"
      logInfo m!"PROBE_KERNEL_CLEAN {n.getId}: {ax}"

elab "audit_bridge_index" : command => do
  Elab.Command.liftTermElabM do
    let pool ← candidates
    let mut clean : Nat := 0
    let mut dirty : Nat := 0
    for n in pool do
      let s := n.toString.toLower
      if ["weakbsd", "fricke", "modularity", "rank", "moment", "continuation", "residue"].any
          (fun k => (s.splitOn k).length > 1) then
        let ci ← getConstInfo n
        if ← isClean n then
          clean := clean+1
          logInfo m!"BRIDGE_CLEAN {n} : {ci.type}"
        else
          dirty := dirty+1
          logInfo m!"BRIDGE_REJECT {n} AXIOMS {← Lean.collectAxioms n}"
    logInfo m!"BRIDGE_INDEX_COUNTS clean={clean} rejected={dirty} pool={pool.size}"

end FearlessHarness
