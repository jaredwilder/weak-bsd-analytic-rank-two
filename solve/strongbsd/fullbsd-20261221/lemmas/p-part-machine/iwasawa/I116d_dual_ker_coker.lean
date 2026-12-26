import Mathlib

/-! Duality of kernel and cokernel: for an endomorphism t of an abelian group A, the characters killed by
the dual of t are exactly the characters of coker t: ker(t^dual) = (coker t)^dual. Applied to T = gamma - 1
on Sel_{p^infty}(E/Q_infty), the Gamma-invariants of the compact dual X are the dual of the Gamma-coinvariants
of Sel - the swap that turns Mazur's formula for X (I110b) into a statement about Sel. -/

open CharacterModule

section Dual
variable {A : Type*} [AddCommGroup A]

/-- the characters of A vanishing on t(A). -/
def killedChars (t : A →+ A) : AddSubgroup (A →+ AddCircle (1 : ℚ)) where
  carrier := {c | c.comp t = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [AddMonoidHom.add_comp, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [AddMonoidHom.neg_comp, ha, neg_zero]

/-- **ker(t^dual) = (coker t)^dual**: characters killed by composing with t are the characters of A/t(A). -/
noncomputable def killedCharsEquiv (t : A →+ A) :
    killedChars t ≃+ (A ⧸ t.range →+ AddCircle (1 : ℚ)) where
  toFun c := QuotientAddGroup.lift t.range c.1 (by
    rintro _ ⟨x, rfl⟩
    have := congrArg (fun f => f x) c.2
    simpa using this)
  invFun d := ⟨d.comp (QuotientAddGroup.mk' t.range), by
    show (d.comp (QuotientAddGroup.mk' t.range)).comp t = 0
    ext x
    show d (QuotientAddGroup.mk' t.range (t x)) = 0
    have h0 : QuotientAddGroup.mk' t.range (t x) = 0 :=
      (QuotientAddGroup.eq_zero_iff (t x)).mpr (AddMonoidHom.mem_range.mpr ⟨x, rfl⟩)
    rw [h0, map_zero]⟩
  left_inv c := by ext x; rfl
  right_inv d := by ext x; rfl
  map_add' c d := by ext x; rfl

theorem card_killedChars (t : A →+ A) :
    Nat.card (killedChars t) = Nat.card (A ⧸ t.range →+ AddCircle (1 : ℚ)) :=
  Nat.card_congr (killedCharsEquiv t).toEquiv

end Dual

#print axioms killedCharsEquiv
#print axioms card_killedChars
