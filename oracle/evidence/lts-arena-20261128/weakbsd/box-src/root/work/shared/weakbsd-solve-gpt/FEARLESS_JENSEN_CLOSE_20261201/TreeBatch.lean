import TreeHarness
/-! One shared index for all positive controls and mathematical walls. -/
namespace FearlessTree
open Lean Meta Elab Tactic FearlessHarness

def probe (ix:Index) (n:Name) (ty:Expr) (fuel budget:Nat) : MetaM Unit := do
  let st ← saveState
  let start ← IO.monoMsNow
  let stat ← IO.mkRef ({} : Receipt)
  let g ← mkFreshExprMVar ty
  let ok ← try solve ix fuel budget stat g.mvarId! catch _ => pure false
  let s ← stat.get
  let val ← instantiateMVars g
  let success := ok && !val.hasMVar && !val.hasFVar
  if !success then st.restore
  logInfo m!"BATCH_PROBE {n} success={success} nodes={s.nodes} retrieved={s.retrieved} trials={s.trials} matched={s.matched} rejected={s.rejected} elapsed_ms={(← IO.monoMsNow) - start}"
  if success then
    addDecl (.thmDecl {name:=n,levelParams:=[],type:=ty,value:=val})
    let ax ← Lean.collectAxioms n
    unless ax.all allowedAxiom do throwError m!"PROBE_AXIOM_REJECT {n} {ax}"
    logInfo m!"BATCH_KERNEL_CLEAN {n} {ax}"

elab "run_bsd_tree_batch" : command => do
  Elab.Command.liftTermElabM do
    let start ← IO.monoMsNow
    let ix ← buildIndex
    logInfo m!"SHARED_INDEX indexed={ix.inserted} skipped={ix.skipped} index_ms={(← IO.monoMsNow) - start}"
    for (n,t) in [
      (`tree_control_rank3,`FearlessClose2605Final.rank_exact),
      (`tree_control_M3,`GPT6HardClose.E2605_explicit_third_half_moment_positive),
      (`tree_control_linear,`FearlessLinearHasse.all_curves_linear_coefficient),
      (`tree_control_jensen,`FearlessJensen.rank_cap_parity),
      (`tree_control_counterexample,`FearlessCrossingCounterexample.reject_crossing_rank_law)] do
      probe ix n (← getConstInfo t).type 4 200
    let h1 ← Elab.Term.elabType (← `(FearlessExplicitClose.H 1=0))
    probe ix `tree_moment_one h1 4 300
    for (n,t) in [
      (`tree_fricke,`FearlessWallRoutes.FrickeBare),
      (`tree_lower,`FearlessWallRoutes.LowerCompatible),
      (`tree_upper,`FearlessWallRoutes.Upper),
      (`tree_low_order,`FearlessLowOrderLower.LowOrderBridge),
      (`tree_jet,`FearlessLocalFricke.JetExistence)] do
      probe ix n (mkConst t) 5 300
    probe ix `tree_full_target (← getConstInfo `WeierstrassCurve.Affine.Rat.weakBSD).type 5 500
end FearlessTree

set_option maxHeartbeats 0
set_option maxRecDepth 10000
run_bsd_tree_batch
