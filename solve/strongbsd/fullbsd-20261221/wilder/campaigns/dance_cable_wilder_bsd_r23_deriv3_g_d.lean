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
    ∀ (g : ℂ → ℂ) (hg : Differentiable ℂ g) (d1 : Differentiable ℂ (deriv g)) (d2 : Differentiable ℂ (deriv (deriv g))), iteratedDeriv 3 (fun z : ℂ => (z - 1) ^ 3 * g z) 1 = 6 * g 1

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r23_deriv3_g_d :
    ∀ (g : ℂ → ℂ) (hg : Differentiable ℂ g) (d1 : Differentiable ℂ (deriv g)) (d2 : Differentiable ℂ (deriv (deriv g))), iteratedDeriv 3 (fun z : ℂ => (z - 1) ^ 3 * g z) 1 = 6 * g 1 := by
  intro g hg d1 d2
  have s : ∀ z : ℂ, HasDerivAt (fun x : ℂ => x - 1) 1 z := fun z => (hasDerivAt_id z).sub_const 1
  have h1 : deriv (fun z : ℂ => (z - 1) ^ 3 * g z) = fun z => 3 * (z - 1) ^ 2 * g z + (z - 1) ^ 3 * deriv g z := by
    funext z
    apply HasDerivAt.deriv
    convert (((s z).pow 3).mul (hg z).hasDerivAt) using 1
    try simp
    try ring
  have h2 : deriv (fun z : ℂ => 3 * (z - 1) ^ 2 * g z + (z - 1) ^ 3 * deriv g z) = fun z => 6 * (z - 1) * g z + 6 * (z - 1) ^ 2 * deriv g z + (z - 1) ^ 3 * deriv (deriv g) z := by
    funext z
    apply HasDerivAt.deriv
    convert (((((s z).pow 2).const_mul (3:ℂ)).mul (hg z).hasDerivAt).add (((s z).pow 3).mul (d1 z).hasDerivAt)) using 1
    try simp
    try ring
  have h3 : deriv (fun z : ℂ => 6 * (z - 1) * g z + 6 * (z - 1) ^ 2 * deriv g z + (z - 1) ^ 3 * deriv (deriv g) z) 1 = 6 * g 1 := by
    apply HasDerivAt.deriv
    convert (((((s 1).const_mul (6:ℂ)).mul (hg 1).hasDerivAt).add ((((s 1).pow 2).const_mul (6:ℂ)).mul (d1 1).hasDerivAt)).add (((s 1).pow 3).mul (d2 1).hasDerivAt)) using 1
    simp
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3]

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r23_deriv3_g_d

#print axioms dance_cable_wilder_bsd_r23_deriv3_g_d
