

/-! ===== 32a4 CLOSE (kbk process r13): y² = x³ - 11x + 14 ===== -/

theorem W34_hprime (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) :
    E32Q_w.LFunction p = (p : ℤ) -
      ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-11) * xy.1 + (14)).card : ℤ) := by
  have h := E32_ap_formula_w p hpF.out hp2
  try simp only at h
  rw [h, E32_red_count_odd_w p hp2]
  push_cast
  ring

theorem E32_hprime' (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) :
    E32Q.LFunction p = (p : ℤ) -
      ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card : ℤ) := by
  have h := E32_ap_formula p hpF.out hp2
  try simp only at h
  rw [h, E32_red_count_odd p hp2]
  push_cast
  ring

theorem W34_count_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-11) * xy.1 + (14)).card : ℤ) =
      ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card : ℤ) := by
  have a := cnt_f p hp2 (fun x => x ^ 3 + (-11) * x + 14)
  have b := cnt_f p hp2 (fun x => x ^ 3 - x)
  try simp only at a b
  rw [a, b, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  have s := sum_chi_32a34 p hp2 1 (Or.inl rfl)
  simp only [mul_one] at s
  rw [s]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  ring

theorem W34_LFunction_eq (n : ℕ) : E32Q_w.LFunction n = E32Q.LFunction n := by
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
    · rw [W34_hprime p h2, E32_hprime' p h2, W34_count_eq p h2]

namespace W34R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -11, 14⟩ : WeierstrassCurve ℚ).toAffine

def S : Finset (Option (ℚ × ℚ)) := {none, some (2, 0), some (1, 2), some (1, -2)}

def g : E.Point → {o : Option (ℚ × ℚ) // o ∈ S}
  | .zero => ⟨none, by simp [S]⟩
  | @Point.some _ _ _ x y h => ⟨some (x, y), by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E] at he
      rcases rat_points_32a4 x y (by linear_combination he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
        simp [S]⟩

theorem g_inj : Function.Injective g := by
  intro P Q hPQ
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · simp only [g, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

instance : Finite E.Point := Finite.of_injective g g_inj

theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P
end W34R

/-- CLOSE #7: weak BSD for 32a4, y² = x³ - 11x + 14. -/
theorem W34_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E32Q_w.toAffine :=
  weakBSD_of_isogenous_to_E32 E32Q_w W34_LFunction_eq
    (by show Module.finrank ℤ W34R.E.Point = _; rw [W34R.rank_zero, E32R.rank_zero])

#print axioms W34_weakBSD
