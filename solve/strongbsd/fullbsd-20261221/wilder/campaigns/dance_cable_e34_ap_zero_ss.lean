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
    ∀ {p : ℕ} [hpf : Fact p.Prime] (hp : p % 4 = 3), (∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) = p ∧ (p : ℤ) + 1 - ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1) = 0

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_e34_ap_zero_ss :
    ∀ {p : ℕ} [hpf : Fact p.Prime] (hp : p % 4 = 3), (∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) = p ∧ (p : ℤ) + 1 - ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1) = 0 := by
  intro p hpf hp
  have h2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; intro h; subst h; norm_num at hp
  have hc : ∀ a : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = a)).card : ℤ) = quadraticChar (ZMod p) a + 1 := by
    intro a
    have := quadraticChar_card_sqrts h2 a
    rw [← this]
    congr 2
    ext y; simp
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one h2, ZMod.card]
    exact_mod_cast ZMod.χ₄_nat_three_mod_four hp
  have hS : (∑ x : ZMod p, quadraticChar (ZMod p) (x^3 - 1156*x)) = 0 := by
    have e : (∑ x : ZMod p, quadraticChar (ZMod p) (x^3 - 1156*x)) = ∑ x : ZMod p, quadraticChar (ZMod p) ((-x)^3 - 1156*(-x)) :=
      (Fintype.sum_equiv (Equiv.neg _) _ _ (fun x => rfl)).symm
    have e2 : ∀ x : ZMod p, quadraticChar (ZMod p) ((-x)^3 - 1156*(-x)) = - quadraticChar (ZMod p) (x^3 - 1156*x) := by
      intro x
      have : (-x)^3 - 1156*(-x) = (-1) * (x^3 - 1156*x) := by ring
      rw [this, map_mul, hneg]; ring
    simp only [e2, Finset.sum_neg_distrib] at e
    linarith
  have key : (∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) = p := by
    simp_rw [hc]
    rw [Finset.sum_add_distrib, hS]
    simp [ZMod.card]
  exact ⟨key, by rw [key]; ring⟩

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_e34_ap_zero_ss

#print axioms dance_cable_e34_ap_zero_ss
