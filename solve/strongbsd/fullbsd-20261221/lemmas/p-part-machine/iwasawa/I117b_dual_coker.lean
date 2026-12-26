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


section Dual2
variable {A : Type*} [AddCommGroup A] (t : A →+ A)

/-- t^dual : c |-> c . t. -/
def dualT : (A →+ AddCircle (1 : ℚ)) →+ (A →+ AddCircle (1 : ℚ)) where
  toFun c := c.comp t
  map_zero' := AddMonoidHom.zero_comp t
  map_add' a b := AddMonoidHom.add_comp a b t

/-- restriction of characters to ker t. -/
def restrictT : (A →+ AddCircle (1 : ℚ)) →+ (t.ker →+ AddCircle (1 : ℚ)) where
  toFun c := c.comp t.ker.subtype
  map_zero' := AddMonoidHom.zero_comp _
  map_add' a b := AddMonoidHom.add_comp a b _

theorem restrictT_surjective : Function.Surjective (restrictT t) := fun c =>
  dual_surjective_of_injective (R := ℤ) (t.ker.subtype.toIntLinearMap) Subtype.val_injective c

theorem range_dualT_eq_ker_restrictT : (dualT t).range = (restrictT t).ker := by
  ext c
  constructor
  · rintro ⟨d, rfl⟩
    rw [AddMonoidHom.mem_ker]
    ext x
    show d (t x.1) = 0
    rw [(AddMonoidHom.mem_ker).mp x.2, map_zero]
  · intro hc
    have hck : t.ker ≤ c.ker := fun x hx => by
      have := congrArg (fun f : t.ker →+ AddCircle (1 : ℚ) => f ⟨x, hx⟩) ((AddMonoidHom.mem_ker).mp hc)
      exact this
    let c₀ : A ⧸ t.ker →+ AddCircle (1 : ℚ) := QuotientAddGroup.lift t.ker c hck
    let e := QuotientAddGroup.quotientKerEquivRange t
    let c₁ : t.range →+ AddCircle (1 : ℚ) := c₀.comp e.symm.toAddMonoidHom
    obtain ⟨d, hd⟩ := dual_surjective_of_injective (R := ℤ) (t.range.subtype.toIntLinearMap)
      Subtype.val_injective c₁
    refine ⟨d, ?_⟩
    ext x
    have h1 : d (t x) = c₁ ⟨t x, AddMonoidHom.mem_range.mpr ⟨x, rfl⟩⟩ :=
      congrArg (fun f : t.range →+ AddCircle (1 : ℚ) => f ⟨t x, AddMonoidHom.mem_range.mpr ⟨x, rfl⟩⟩) hd
    have h2 : e.symm ⟨t x, AddMonoidHom.mem_range.mpr ⟨x, rfl⟩⟩ = (x : A ⧸ t.ker) := by
      rw [AddEquiv.symm_apply_eq]; rfl
    show d (t x) = c x
    rw [h1]
    show c₀ (e.symm ⟨t x, _⟩) = c x
    rw [h2]
    rfl

/-- **coker(t^dual) = (ker t)^dual**. -/
noncomputable def cokerDualEquiv :
    ((A →+ AddCircle (1 : ℚ)) ⧸ (dualT t).range) ≃+ (t.ker →+ AddCircle (1 : ℚ)) :=
  (QuotientAddGroup.quotientAddEquivOfEq (range_dualT_eq_ker_restrictT t)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (restrictT_surjective t))

end Dual2

#print axioms killedCharsEquiv
#print axioms range_dualT_eq_ker_restrictT
#print axioms cokerDualEquiv
