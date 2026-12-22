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
    ∀ (r : ℕ) (L LD : ℂ → ℂ) (hL : AnalyticAt ℂ L 1) (h3 : analyticOrderAt L 1 = r) (hD : AnalyticAt ℂ LD 1) (hne : LD 1 ≠ 0), meromorphicTrailingCoeffAt (L * LD) 1 = meromorphicTrailingCoeffAt L 1 * LD 1 ∧ meromorphicTrailingCoeffAt (L * LD) 1 ≠ 0

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r47_any_order :
    ∀ (r : ℕ) (L LD : ℂ → ℂ) (hL : AnalyticAt ℂ L 1) (h3 : analyticOrderAt L 1 = r) (hD : AnalyticAt ℂ LD 1) (hne : LD 1 ≠ 0), meromorphicTrailingCoeffAt (L * LD) 1 = meromorphicTrailingCoeffAt L 1 * LD 1 ∧ meromorphicTrailingCoeffAt (L * LD) 1 ≠ 0 := by
  intro r L LD hL h3 hD hne
  obtain ⟨g, hg, hg0, hev⟩ := (hL.analyticOrderAt_eq_natCast (n := r)).mp (by exact_mod_cast h3)
  have hl : meromorphicTrailingCoeffAt L 1 = g 1 := AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := r) hg hg0 (hev.filter_mono nhdsWithin_le_nhds)
  have hm : meromorphicTrailingCoeffAt (L * LD) 1 = meromorphicTrailingCoeffAt L 1 * LD 1 := by
    rw [MeromorphicAt.meromorphicTrailingCoeffAt_mul hL.meromorphicAt hD.meromorphicAt, AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero hD hne]
  refine ⟨hm, ?_⟩
  rw [hm, hl]
  exact mul_ne_zero hg0 hne

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r47_any_order

#print axioms dance_cable_wilder_bsd_r47_any_order
