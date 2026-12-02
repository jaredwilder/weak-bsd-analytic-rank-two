import FastSearch
import ExactTwoIndex32
import OneGeneratorRankGap
/-!
SHARED GPT/CLAUDE BSD CLOSE HARNESS — FAST hard-math goal triage.

Unlike the earlier 11,408-declaration full environment scan, reuses
peer's curated `FastSearch` 113-name candidate pool and appends EXACTLY
the newest relevant proven arithmetic/analytic theorems. Conclusion-head
indexing and small explicit budgets make an auditable fast-pass. EVERY
candidate is checked with `Lean.collectAxioms` before its result can be
accepted. Any failure installs NO new theorem. The search is incomplete;
a failure is NOT a disproof of the conjecture.

Controls must succeed: exact index32, torsion4, all-curves rank1 gap,
third moment >0, analytic order 1 or 3.
Still open: exact first moment=0, rank-one Euler-index bridge, and the
LITERAL universal weakBSD type. No IOUs, no added axioms, no placeholders.
-/
namespace GPT6RankOneObstruction
open Lean Meta Elab Tactic FearlessHarness
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def newNames : Array Name := #[
  `GPT6RankOneObstruction.E2605_exact_twodivision_quotient_card,
  `GPT6RankOneObstruction.E2605_exact_two_torsion_card,
  `GPT6RankOneObstruction.E2605_rank_one_quotient_ceiling_is_eight,
  `GPT6RankOneObstruction.E2605_quotient_by_any_point_rank_ge_two,
  `GPT6RankOneObstruction.universal_quotient_by_one_point_rank_gap,
  `GPT6RankOneObstruction.E2605_two_index_is_eight_times_torsion,
  `GPT6RankOneObstruction.E2605_two_index_exceeds_rankone_bound,
  `GPT6RankOneObstruction.universal_index_rejects_rankone_of_rank_ge_two,
  `GPT6HardClose.E2605_explicit_third_half_moment_positive,
  `GPT6HardClose.E2605_explicit_meromorphic_order_one_or_three,
  `GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero,
  `FearlessExplicitClose.rank3_of_first_third,
  `FearlessExplicitClose.order_one_if_first_nonzero,
  `FearlessClose2605Final.rank_exact,
  `FearlessUniversalRankAttack.index_formula,
  `FearlessUniversalRankAttack.rank_from_index
]

def priorityPool : MetaM (Array Candidate) := do
  let env ← getEnv
  let mut out ← fastPool
  for n in newNames do
    if let some ci := env.find? n then
      out := out.push ⟨n, shape ci.type, domainTags ci.type⟩
  return out

def focusedProbe (pool : Array Candidate) (n : Name) (ty : Expr)
    (fuel budget : Nat) : MetaM Unit := do
  let st ← saveState
  let start ← IO.monoMsNow
  let stats ← IO.mkRef ({} : Stats)
  let g ← mkFreshExprMVar ty
  let ok ← try solve pool fuel budget stats true g.mvarId! catch _ => pure false
  let ss ← stats.get
  let val ← instantiateMVars g
  let success := ok && !val.hasMVar && !val.hasFVar
  if success then
    addDecl (.thmDecl {name:=n,levelParams:=[],type:=ty,value:=val})
    let ax ← Lean.collectAxioms n
    unless ax.all allowedAxiom do
      throwError m!"GATE_AXIOM_REJECT {n} {ax}"
    logInfo m!"GATE_PROOF_KERNEL_CLEAN {n} {ax}"
  else st.restore
  logInfo m!"GATE_PROBE name={n} proved={success} pool={pool.size} trials={ss.trials} matches={ss.matched} rejected={ss.rejected} elapsed_ms={(← IO.monoMsNow)-start}"

elab "run_rankone_gate_search" : command => do
  Elab.Command.liftTermElabM do
    let started ← IO.monoMsNow
    let pool ← priorityPool
    logInfo m!"GATE_HARNESS_INDEX curated_pool={pool.size} construction_ms={(← IO.monoMsNow)-started}"
    for (n,t) in [
      (`gate_control_quotient32,`GPT6RankOneObstruction.E2605_exact_twodivision_quotient_card),
      (`gate_control_torsion4,`GPT6RankOneObstruction.E2605_exact_two_torsion_card),
      (`gate_control_onepoint,`GPT6RankOneObstruction.E2605_quotient_by_any_point_rank_ge_two),
      (`gate_control_universal,`GPT6RankOneObstruction.universal_quotient_by_one_point_rank_gap),
      (`gate_control_M3,`GPT6HardClose.E2605_explicit_third_half_moment_positive),
      (`gate_control_order,`GPT6HardClose.E2605_explicit_meromorphic_order_one_or_three)] do
      focusedProbe pool n (← getConstInfo t).type 3 100
    -- These are the ACTUAL mathematically missing gates, not IOU placeholders.
    let h1 ← Elab.Term.elabType (← `(FearlessExplicitClose.H 1 = 0))
    focusedProbe pool `GATE_NOT_PROVED_exact_first_moment h1 4 300
    let euler ← Elab.Term.elabType
      (← `(FearlessExplicitClose.H 1 ≠ 0 →
        FearlessUniversalRankAttack.index2 (FearlessSquarefreeAnalytic.W 2605)
          ≤ 2 * FearlessUniversalRankAttack.torsion2 (FearlessSquarefreeAnalytic.W 2605)))
    focusedProbe pool `GATE_NOT_PROVED_rankone_index euler 4 300
    focusedProbe pool `GATE_NOT_PROVED_full_original_BSD
      (← getConstInfo `WeierstrassCurve.Affine.Rat.weakBSD).type 4 500

run_rankone_gate_search
end GPT6RankOneObstruction
