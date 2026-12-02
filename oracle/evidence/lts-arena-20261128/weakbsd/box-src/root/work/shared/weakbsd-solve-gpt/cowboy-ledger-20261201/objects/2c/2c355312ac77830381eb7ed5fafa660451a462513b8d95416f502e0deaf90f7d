import Mathlib
-- thinkbigger: twist law, square case, any field: y^2=x^3-x  ~  y^2=x^3-u^4 x
theorem twist_sq_card {F : Type*} [Field F] (u : F) (hu : u ≠ 0) :
    Nat.card {xy : F × F // xy.2^2 = xy.1^3 - xy.1} = Nat.card {xy : F × F // xy.2^2 = xy.1^3 - u^4 * xy.1} := by
  apply Nat.card_congr
  refine { toFun := fun q => ⟨(u^2 * q.1.1, u^3 * q.1.2), by have h := q.2; simp only at h ⊢; linear_combination u^6 * h⟩,
           invFun := fun q => ⟨(q.1.1 / u^2, q.1.2 / u^3), by have h := q.2; simp only at h ⊢; field_simp; linear_combination h⟩,
           left_inv := fun q => by ext <;> simp <;> field_simp,
           right_inv := fun q => by ext <;> simp <;> field_simp }
#print axioms twist_sq_card
