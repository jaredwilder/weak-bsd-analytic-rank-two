

/-! GAP A piece 26: the f-side q-series Fk(800x) = (1/20)·Σ' n, χ₅(n)·hc(n)·e^{−2πnx}. -/

theorem T_bounds : ∀ t ∈ T, t.2.1 < 20 ∧ t.2.2 < 20 := by decide

theorem chi5_sq_congr (X Y : ℤ) :
    chi5i (X ^ 2 + Y ^ 2) = chi5n ((X % 20).toNat ^ 2 + (Y % 20).toNat ^ 2) := by
  have ha : 0 ≤ X % 20 := Int.emod_nonneg X (by norm_num)
  have hb : 0 ≤ Y % 20 := Int.emod_nonneg Y (by norm_num)
  have hX : X = 20 * (X / 20) + X % 20 := by omega
  have hY : Y = 20 * (Y / 20) + Y % 20 := by omega
  set a := X % 20
  set b := Y % 20
  set q := X / 20
  set q' := Y / 20
  have hsq : X ^ 2 + Y ^ 2 = (a ^ 2 + b ^ 2) + 5 * (8 * (q * a + q' * b) + 80 * (q ^ 2 + q' ^ 2)) := by
    rw [hX, hY]; ring
  unfold chi5i chi5n
  have hcast : (((a.toNat ^ 2 + b.toNat ^ 2 : ℕ)) : ℤ) = a ^ 2 + b ^ 2 := by
    push_cast [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]; rfl
  have h5 : (X ^ 2 + Y ^ 2) % 5 = (((a.toNat ^ 2 + b.toNat ^ 2 : ℕ) % 5 : ℕ) : ℤ) := by
    rw [hsq, Int.natCast_mod, hcast]; omega
  rw [h5]
  generalize ((a.toNat ^ 2 + b.toNat ^ 2) % 5) = k
  have : k % 5 = k ∨ True := Or.inr trivial
  split_ifs <;> first | rfl | omega

theorem Fterm_eq (X Y : ℤ) (v : ℂ) :
    (T.map (fun t => (t.1 : ℂ) * (if X % 20 = ((t.2.2 : ℕ) : ℤ) ∧ Y % 20 = ((t.2.1 : ℕ) : ℤ) then v else 0))).sum =
      if Normd X Y then ((chi5i (X ^ 2 + Y ^ 2) : ℤ) : ℂ) * v else 0 := by
  have ha : 0 ≤ X % 20 := Int.emod_nonneg X (by norm_num)
  have hb : 0 ≤ Y % 20 := Int.emod_nonneg Y (by norm_num)
  set r1 := (X % 20).toNat with hr1
  set r2 := (Y % 20).toNat with hr2
  have e1 : X % 20 = (r1 : ℤ) := by rw [hr1, Int.toNat_of_nonneg ha]
  have e2 : Y % 20 = (r2 : ℤ) := by rw [hr2, Int.toNat_of_nonneg hb]
  have key := T_residue r1 (by omega) r2 (by omega)
  have hmap : (T.map (fun t => (t.1 : ℂ) * (if X % 20 = ((t.2.2 : ℕ) : ℤ) ∧ Y % 20 = ((t.2.1 : ℕ) : ℤ) then v else 0))) =
      T.map (fun t => (((if r1 = t.2.2 ∧ r2 = t.2.1 then t.1 else 0 : ℤ)) : ℂ) * v) := by
    apply List.map_congr_left
    intro t _
    rw [e1, e2]
    by_cases h : r1 = t.2.2 ∧ r2 = t.2.1
    · rw [if_pos (by exact_mod_cast h), if_pos h]
    · rw [if_neg (by intro h'; exact h ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩), if_neg h]; simp
  rw [hmap, List.sum_map_mul_right]
  have hcast : (T.map (fun t => (((if r1 = t.2.2 ∧ r2 = t.2.1 then t.1 else 0 : ℤ)) : ℂ))).sum =
      (((T.map (fun t => if r1 = t.2.2 ∧ r2 = t.2.1 then t.1 else 0)).sum : ℤ) : ℂ) := by
    rw [Int.cast_list_sum, List.map_map]; rfl
  rw [hcast, key, chi5_sq_congr]
  have hN : Normd X Y ↔ (r1 % 2 = 1 ∧ r2 % 2 = 0 ∧ (r1 + r2) % 4 = 1) := by
    unfold Normd; omega
  by_cases h : Normd X Y
  · rw [if_pos (hN.1 h), if_pos h]
  · rw [if_neg (fun h' => h (hN.2 h')), if_neg h]; simp

#print axioms Fterm_eq
