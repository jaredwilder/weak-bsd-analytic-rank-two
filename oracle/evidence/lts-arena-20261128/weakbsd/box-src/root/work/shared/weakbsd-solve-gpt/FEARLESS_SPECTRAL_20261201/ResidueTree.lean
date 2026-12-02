import RankinAnalytic
import TateActual
import CoreSearch
import Lean.Meta.DiscrTree
/-! Proof-search engine with shared discrimination index. It never trusts a
search hit until an actual application succeeds and its axioms are audited.
The index is heuristic and incomplete, not evidence that a theorem cannot
exist. -/
namespace FearlessTree
open Lean Meta Elab Tactic FearlessHarness

structure Index where
  tree : DiscrTree Name := {}
  inserted : Nat := 0
  skipped : Nat := 0
  deriving Inhabited

def guarded {α} (m : MetaM α) : MetaM α :=
  withOptions (fun o=>o.set `maxRecDepth (1024:Nat)) m

def buildIndex : MetaM Index := do
  let ns ← candidates
  let mut ix : Index := {}
  for n in ns do
    let st ← saveState
    try
      let keys ← guarded do
        let c ← mkConstWithFreshMVarLevels n
        let (_,_,ty) ← forallMetaTelescope (← inferType c)
        DiscrTree.mkPath ty
      if keys == #[DiscrTree.Key.star] ||
          keys == #[DiscrTree.Key.const `Eq 3,DiscrTree.Key.star,DiscrTree.Key.star,DiscrTree.Key.star] then
        ix := {ix with skipped := ix.skipped+1}
      else
        ix := {ix with tree := ix.tree.insertKeyValue keys n, inserted := ix.inserted+1}
    catch _ =>
      ix := {ix with skipped := ix.skipped+1}
    st.restore
  return ix

structure Receipt where
  nodes : Nat := 0
  retrieved : Nat := 0
  trials : Nat := 0
  matched : Nat := 0
  rejected : Nat := 0
  failures : Nat := 0
  deriving Inhabited

partial def solve (ix : Index) (fuel budget : Nat) (stat : IO.Ref Receipt)
    (g : MVarId) : MetaM Bool := g.withContext do
  if ← g.isAssigned then return true
  if fuel == 0 || (← stat.get).trials ≥ budget then return false
  stat.modify fun s=>{s with nodes:=s.nodes+1}
  let st ← saveState
  try
    if ← guarded (withReducible g.assumptionCore) then return true
    guarded (withReducible g.refl)
    return true
  catch _ => pure ()
  st.restore
  let ty ← g.getType
  if ty.isForall then
    let st ← saveState
    try
      let (_,g') ← g.intro1P
      if ← solve ix fuel budget stat g' then return true
    catch _ => pure ()
    st.restore
  let ns ← try guarded (ix.tree.getMatch ty) catch _ => pure #[]
  stat.modify fun s=>{s with retrieved:=s.retrieved+ns.size}
  -- Direct candidates first; retrieval is structural rather than scanning
  -- thousands of generic Eq conclusions.
  for n in ns do
    if (← stat.get).trials ≥ budget then break
    let st ← saveState
    stat.modify fun s=>{s with trials:=s.trials+1}
    try
      unless ← guarded (isClean n) do
        stat.modify fun s=>{s with rejected:=s.rejected+1}
        throwError "DIRTY_CANDIDATE"
      let gs ← guarded (g.applyConst n)
      stat.modify fun s=>{s with matched:=s.matched+1}
      let mut ok := true
      for h in gs do
        if !(← solve ix (fuel-1) budget stat h) then
          ok := false
          break
      if ok then
        logInfo m!"TREE_DEPENDENCY {n}"
        return true
    catch _ =>
      stat.modify fun s=>{s with failures:=s.failures+1}
    st.restore
  return false

elab "tree_close" fuel:num budget:num : tactic => do
  let g ← getMainGoal
  let start ← IO.monoMsNow
  let ix ← liftMetaM buildIndex
  let built ← IO.monoMsNow
  let stat ← IO.mkRef ({} : Receipt)
  let ok ← liftMetaM (solve ix fuel.getNat budget.getNat stat g)
  let s ← stat.get
  logInfo m!"TREE_RECEIPT success={ok} indexed={ix.inserted} skipped={ix.skipped} index_ms={built - start} search_ms={(← IO.monoMsNow) - built} nodes={s.nodes} retrieved={s.retrieved} trials={s.trials} matched={s.matched} rejected={s.rejected} failures={s.failures}"
  if ok then replaceMainGoal [] else throwError "TREE_EXHAUSTED"
end FearlessTree
