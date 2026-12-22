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
    ∀ (r : ℕ), ∀ g : ℂ → ℂ, ContDiff ℂ (⊤ : ℕ∞) g → iteratedDeriv r (fun z : ℂ => (z - 1) ^ r * g z) 1 = (r.factorial : ℂ) * g 1

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r29_bridge_r_d :
    ∀ (r : ℕ), ∀ g : ℂ → ℂ, ContDiff ℂ (⊤ : ℕ∞) g → iteratedDeriv r (fun z : ℂ => (z - 1) ^ r * g z) 1 = (r.factorial : ℂ) * g 1 := by
  intro r
  induction r with
  | zero => intro g _; simp
  | succ k ih =>
    intro g hg
    have hd : Differentiable ℂ g := hg.differentiable (by simp)
    have hg1 : ContDiff ℂ (⊤ : ℕ∞) (deriv g) := by simpa using ContDiff.iterate_deriv 1 hg
    have e : deriv (fun z : ℂ => (z - 1) ^ (k + 1) * g z) = fun z => (z - 1) ^ k * (((k : ℂ) + 1) * g z + (z - 1) * deriv g z) := by
      funext z
      have h := ((((hasDerivAt_id z).sub_const (1:ℂ)).pow (k + 1)).mul (hd z).hasDerivAt)
      refine h.deriv.trans ?_
      simp only [id, Nat.add_sub_cancel, Pi.pow_apply]
      push_cast
      ring
    rw [iteratedDeriv_succ', e]
    have hgt : ContDiff ℂ (⊤ : ℕ∞) (fun z : ℂ => ((k : ℂ) + 1) * g z + (z - 1) * deriv g z) :=
      (contDiff_const.mul hg).add ((contDiff_id.sub contDiff_const).mul hg1)
    rw [ih _ hgt]
    simp [Nat.factorial_succ]
    ring

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r29_bridge_r_d

#print axioms dance_cable_wilder_bsd_r29_bridge_r_d
