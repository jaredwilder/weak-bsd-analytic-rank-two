import E2605GeometricRelease
import TreeBatch
/-! One shared index for direct geometric bridge probes. -/
namespace FearlessGeometry
open Lean Meta Elab Tactic FearlessTree FearlessHarness FearlessSquarefreeAnalytic FearlessHeight
elab "run_geometric_batch" : command => do
  Elab.Command.liftTermElabM do
    let start ← IO.monoMsNow
    let ix ← buildIndex
    logInfo m!"GEOMETRIC_INDEX indexed={ix.inserted} skipped={ix.skipped} index_ms={(← IO.monoMsNow) - start}"
    for (n,t) in [
      (`geo_control_equation,`FearlessGeometry.XY_equation),
      (`geo_control_fricke,`FearlessGeometry.E2605_phi_fricke),
      (`geo_control_height,`FearlessHeight.E2605_height_quantized)] do
      probe ix n (← getConstInfo t).type 4 200
    let r ← Elab.Term.elabType (← `(∃ (m:ℂ), m≠0 ∧ ∃ P:(W 2605).toAffine.Point,
        rationalMap P = cmSum m))
    probe ix `geo_rational_trace r 5 400
    let h ← Elab.Term.elabType (← `(∃ (m:ℂ) (P:(W 2605).toAffine.Point) (c:ℝ),
        m≠0 ∧ rationalMap P=cmSum m ∧ 0<c ∧ FearlessExplicitClose.H 1 =
        c*canonicalHeight (W 2605).toAffine P ∧ FearlessExplicitClose.H 1≤c/10^46))
    probe ix `geo_actual_height_close h 5 400
    let h1 ← Elab.Term.elabType (← `(FearlessExplicitClose.H 1=0))
    probe ix `geo_exact_first_moment h1 5 400
    probe ix `geo_full_target (← getConstInfo `WeierstrassCurve.Affine.Rat.weakBSD).type 6 500
end FearlessGeometry
set_option maxHeartbeats 0
set_option maxRecDepth 10000
run_geometric_batch
