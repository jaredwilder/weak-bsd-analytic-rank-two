import Mathlib

/-- THE GLUE BLADE. `metabridge` discharges a step the speaker only had to STATE. -/
macro "metabridge" : tactic => `(tactic|
  first
    | (omega)
    | (norm_num; done)
    | (simp_all; done)
    | (ring)
    | (linarith)
    | (nlinarith)
    | (positivity)
    | (gcongr)
    | (push_cast; ring)
    | (push_cast; omega)
    | (field_simp; ring)
    | (aesop)
    | (exact?)
    | (solve_by_elim)
    | (decide))



set_option format.width 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open BigOperators Finset

def _closer_frozen_stmt : Prop :=
    ∀ (g LD : ℂ → ℂ) (hg : AnalyticAt ℂ g 1) (hgne : g 1 ≠ 0) (hD : AnalyticAt ℂ LD 1) (hne : LD 1 ≠ 0) (r : ℕ), meromorphicTrailingCoeffAt ((fun z : ℂ => (z - 1) ^ r) * g * LD) 1 = g 1 * LD 1

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r28_rankr :
    ∀ (g LD : ℂ → ℂ) (hg : AnalyticAt ℂ g 1) (hgne : g 1 ≠ 0) (hD : AnalyticAt ℂ LD 1) (hne : LD 1 ≠ 0) (r : ℕ), meromorphicTrailingCoeffAt ((fun z : ℂ => (z - 1) ^ r) * g * LD) 1 = g 1 * LD 1 := by
  intro g LD hg hgne hD hne r
  classical
  have hl : MeromorphicAt (fun z : ℂ => z - 1) 1 := (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hp : ∀ n : ℕ, MeromorphicAt (fun z : ℂ => (z - 1) ^ n) 1 := fun n => ((analyticAt_id.sub analyticAt_const).pow n).meromorphicAt
  have tc : ∀ n : ℕ, meromorphicTrailingCoeffAt (fun z : ℂ => (z - 1) ^ n) 1 = 1 := by
    intro n
    induction n with
    | zero => simp [meromorphicTrailingCoeffAt_const]
    | succ k ih =>
      have e : (fun z : ℂ => (z - 1) ^ (k + 1)) = (fun z : ℂ => (z - 1) ^ k) * (fun z : ℂ => z - 1) := by
        funext z; simp [pow_succ]
      rw [e, MeromorphicAt.meromorphicTrailingCoeffAt_mul (hp k) hl, ih, meromorphicTrailingCoeffAt_id_sub_const]
      simp
  rw [MeromorphicAt.meromorphicTrailingCoeffAt_mul ((hp r).mul hg.meromorphicAt) hD.meromorphicAt, MeromorphicAt.meromorphicTrailingCoeffAt_mul (hp r) hg.meromorphicAt, tc r, AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero hg hgne, AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero hD hne]
  simp

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r28_rankr

#print axioms dance_cable_wilder_bsd_r28_rankr
