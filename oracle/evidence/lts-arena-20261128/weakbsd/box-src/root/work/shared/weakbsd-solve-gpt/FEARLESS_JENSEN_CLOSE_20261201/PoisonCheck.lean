import ExpandedBatch
/-! Dedicated negative control with exactly one indexed dirty theorem. -/
namespace FearlessTree
open Lean Meta Elab Tactic FearlessHarness
elab "check_poison" : command => do
  Elab.Command.liftTermElabM do
    let tree ← ({} : DiscrTree Name).insert (mkConst `False) `FearlessTree.Poison.false_from_poison
    let g ← mkFreshExprMVar (mkConst `False)
    let stats ← IO.mkRef ({} : Receipt)
    let ok ← solve {tree:=tree,inserted:=1} 2 10 stats g.mvarId!
    let s ← stats.get
    unless !ok && s.rejected==1 do throwError "NEGATIVE_CONTROL_FAILED"
    logInfo m!"NEGATIVE_CONTROL_PASS success={ok} rejected={s.rejected}"
end FearlessTree
check_poison
