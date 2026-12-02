

/-! ===== 32a1 CLOSE (kbk process r9/r10): y² = x³ + 4x has 32a's L-coefficients, rank 0, hence WeakBSD by transfer
from the CLEAN E32 close. Count bridge (card_32a1_eq_32a) is in this file's preamble. ===== -/

theorem W32_hprime (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) :
    E32Q_w.LFunction p = (p : ℤ) -
      ((Finset.univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + 4 * q.1).card : ℤ) := by
  have h := E32_ap_formula_w p hpF.out hp2
  simp only at h
  rw [h, E32_red_count_odd_w p hp2]
  push_cast
  ring

theorem E32_hprime_odd (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) :
    E32Q.LFunction p = (p : ℤ) -
      ((Finset.univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + (-1) * q.1).card : ℤ) := by
  have h := E32_ap_formula p hpF.out hp2
  simp only at h
  rw [h, E32_red_count_odd p hp2]
  have e : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (Finset.univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + (-1) * q.1) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor <;> intro h <;> linear_combination h
  rw [e]
  push_cast
  ring

theorem W32_LFunction_eq (n : ℕ) : E32Q_w.LFunction n = E32Q.LFunction n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative E32Q_w)
    (WeierstrassCurve.LFunction_isMultiplicative E32Q)
    (fun p => if p = 2 then 0 else (p : ℤ)) ?_ (fun p hp k => E32_LFunction_rec_w p hp k)
    (fun p hp k => E32_LFunction_rec p hp k)
  · rw [h]
  · intro p hp
    haveI := Fact.mk hp
    by_cases h2 : p = 2
    · subst h2
      have a := E32_LFunction_ppow_zero_w 1 le_rfl
      have b := E32_LFunction_ppow_zero 1 le_rfl
      rw [pow_one] at a b
      rw [a, b]
    · rw [W32_hprime p h2, E32_hprime_odd p h2, card_32a1_eq_32a p h2]

/-- THE CLOSE #6: weak BSD for 32a1, y² = x³ + 4x. -/
theorem W32_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E32Q_w.toAffine :=
  weakBSD_of_isogenous_to_E32 E32Q_w W32_LFunction_eq
    (by show Module.finrank ℤ W32a1R.E.Point = _; rw [W32a1R.rank_zero, E32R.rank_zero])

#print axioms W32_weakBSD
