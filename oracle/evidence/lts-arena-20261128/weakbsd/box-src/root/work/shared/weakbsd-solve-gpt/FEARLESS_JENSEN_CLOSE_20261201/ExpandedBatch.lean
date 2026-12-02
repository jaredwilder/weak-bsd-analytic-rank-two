import TreeBatch
/-! Unfold proposition wrappers and inspect the actual mathematical goals.
A dedicated poison theorem is a negative control and cannot be accepted. -/
namespace FearlessTree
open Lean Meta Elab Tactic FearlessHarness
namespace Poison
axiom poison : False
theorem false_from_poison : False := poison
end Poison

elab "run_expanded_batch" : command => do
  Elab.Command.liftTermElabM do
    let start ← IO.monoMsNow
    let ix ← buildIndex
    logInfo m!"EXPANDED_INDEX indexed={ix.inserted} skipped={ix.skipped} index_ms={(← IO.monoMsNow) - start}"
    for (n,t) in [
      (`expanded_fricke,`FearlessWallRoutes.FrickeBare),
      (`expanded_lower,`FearlessWallRoutes.LowerCompatible),
      (`expanded_upper,`FearlessWallRoutes.Upper),
      (`expanded_low_order,`FearlessLowOrderLower.LowOrderBridge),
      (`expanded_jet,`FearlessLocalFricke.JetExistence)] do
      let ty ← whnf (mkConst t)
      probe ix n ty 5 300
    probe ix `expanded_poison (mkConst `False) 2 50
end FearlessTree
set_option maxHeartbeats 0
set_option maxRecDepth 10000
run_expanded_batch
