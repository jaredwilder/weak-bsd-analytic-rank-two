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
    ∀ (f g f1 f2 g1 : ℂ → ℂ) (g2 a : ℂ) (hf : HasDerivAt f (f1 a) a) (hf1 : HasDerivAt f1 (f2 a) a) (hg : HasDerivAt g (g1 a) a) (hg1 : HasDerivAt g1 g2 a) (h0 : f a = 0) (h1 : f1 a = 0), HasDerivAt (fun x => f1 x * g x + f x * g1 x) (f2 a * g a) a

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r2_twist_secondderiv :
    ∀ (f g f1 f2 g1 : ℂ → ℂ) (g2 a : ℂ) (hf : HasDerivAt f (f1 a) a) (hf1 : HasDerivAt f1 (f2 a) a) (hg : HasDerivAt g (g1 a) a) (hg1 : HasDerivAt g1 g2 a) (h0 : f a = 0) (h1 : f1 a = 0), HasDerivAt (fun x => f1 x * g x + f x * g1 x) (f2 a * g a) a := by
  intro f g f1 f2 g1 g2 a hf hf1 hg hg1 h0 h1
  have := (hf1.mul hg).add (hf.mul hg1)
  convert this using 1
  rw [h0, h1]; ring

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r2_twist_secondderiv

#print axioms dance_cable_wilder_bsd_r2_twist_secondderiv
