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
    ∀ {p : ℕ} [hpf : Fact p.Prime] (hp2' : p ≠ 2) (h17 : p ≠ 17), (4 : ℤ) ∣ ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1)

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_e34_four_divides_Np_all :
    ∀ {p : ℕ} [hpf : Fact p.Prime] (hp2' : p ≠ 2) (h17 : p ≠ 17), (4 : ℤ) ∣ ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1) := by
  intro p hpf hp2' h17
  have hodd := hpf.out.mod_two_eq_one_iff_ne_two.mpr hp2'
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hp | hp
  · have L1 : (4 : ℤ) ∣ ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1) := by
        classical
        have hp2 : p ≠ 2 := by intro h; subst h; norm_num at hp
        have h2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
        set f : ZMod p → ZMod p := fun x => x^3 - 1156*x with hf
        set S := Finset.univ.filter (fun x : ZMod p => IsSquare (f x) ∧ f x ≠ 0) with hS
        set Z := Finset.univ.filter (fun x : ZMod p => f x = 0) with hZ
        have hfib : ∀ a : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = a)).card : ℤ) =
            if a = 0 then 1 else if IsSquare a then 2 else 0 := by
          intro a
          have hc := quadraticChar_card_sqrts h2 a
          have e : ((Finset.univ.filter (fun y : ZMod p => y^2 = a)).card : ℤ) = quadraticChar (ZMod p) a + 1 := by
            rw [← hc]; congr 2; ext y; simp
          rw [e]
          by_cases h0 : a = 0
          · simp [h0]
          · by_cases hs : IsSquare a
            · rw [if_neg h0, if_pos hs, (quadraticChar_one_iff_isSquare h0).mpr hs]; norm_num
            · rw [if_neg h0, if_neg hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]; norm_num
        have hsum : (∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = f x)).card : ℤ)) = 2 * S.card + Z.card := by
          have e : ∀ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = f x)).card : ℤ) =
              2 * (if x ∈ S then 1 else 0) + (if x ∈ Z then 1 else 0) := by
            intro x
            rw [hfib]
            by_cases h0 : f x = 0 <;> by_cases hs : IsSquare (f x) <;> simp [hS, hZ, h0, hs]
          simp_rw [e]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
        have h34 : (34 : ZMod p) ≠ 0 := by
          intro h
          have hd : p ∣ 34 := by
            have := (ZMod.natCast_eq_zero_iff 34 p).mp (by exact_mod_cast h)
            exact this
          have hle : p ≤ 34 := Nat.le_of_dvd (by norm_num) hd
          have hpr := hpf.out
          interval_cases p <;> first | omega | exact absurd hpr (by norm_num)
        have h68 : (34 : ZMod p) ≠ -34 := by
          intro h
          have : (2 : ZMod p) * 34 = 0 := by linear_combination h
          rcases mul_eq_zero.mp this with h' | h'
          · have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h')
            have hpr := hpf.out
            have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) this
            interval_cases p <;> first | omega | exact absurd hpr (by norm_num)
          · exact h34 h'
        have hZ3 : Z.card = 3 := by
          have hZeq : Z = {0, 34, -34} := by
            ext x
            simp only [hZ, hf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h
              have hh : x * ((x - 34) * (x + 34)) = 0 := by linear_combination h
              rcases mul_eq_zero.mp hh with h1 | h1
              · exact Or.inl h1
              · rcases mul_eq_zero.mp h1 with h2 | h2
                · exact Or.inr (Or.inl (by linear_combination h2))
                · exact Or.inr (Or.inr (by linear_combination h2))
            · rintro (h | h | h) <;> subst h <;> norm_num [hf]
          rw [hZeq, Finset.card_insert_of_notMem, Finset.card_pair h68]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => h34 h.symm, fun h => h34 (by linear_combination h)⟩
        have hSeven : Even S.card := by
          have hm1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
          have hneg : ∀ x ∈ S, -x ∈ S := by
            intro x hx
            simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            have e : f (-x) = (-1) * f x := by simp only [hf]; ring
            rw [e]
            exact ⟨hm1.mul hx.1, mul_ne_zero (by norm_num) hx.2⟩
          let g : Function.End S := fun x => ⟨-x.1, hneg x.1 x.2⟩
          have hg : g ^ 2 ^ 1 = 1 := by
            rw [pow_one, sq]; funext x; apply Subtype.ext; show -(-x.1) = x.1; simp
          have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hg
          have hfix : Fintype.card (Function.fixedPoints g) = 0 := by
            rw [Fintype.card_eq_zero_iff]
            constructor
            rintro ⟨x, hx⟩
            have h1 : -x.1 = x.1 := congrArg Subtype.val hx
            have h2x : (2 : ZMod p) * x.1 = 0 := by linear_combination -h1
            have hx0 : x.1 = 0 := by
              rcases mul_eq_zero.mp h2x with h | h
              · exfalso
                have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
                have hpr := hpf.out
                have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) this
                interval_cases p <;> first | omega | exact absurd hpr (by norm_num)
              · exact h
            have hxS := x.2
            simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
            apply hxS.2
            rw [hx0]; simp [hf]
          rw [hfix, Fintype.card_coe] at hmod
          exact Nat.even_iff.mpr hmod
        have : (∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) = 2 * S.card + 3 := by
          simpa [hZ3, f] using hsum
        rw [this]
        obtain ⟨k, hk⟩ := hSeven
        rw [hk]
        exact ⟨k + 1, by push_cast; ring⟩

    exact L1
  · have L3 : (∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) = p ∧ (p : ℤ) + 1 - ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1) = 0 := by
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
    rw [L3.1]
    have h4 : ((p : ℤ) % 4) = 3 := by exact_mod_cast hp
    omega

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_e34_four_divides_Np_all

#print axioms dance_cable_e34_four_divides_Np_all
