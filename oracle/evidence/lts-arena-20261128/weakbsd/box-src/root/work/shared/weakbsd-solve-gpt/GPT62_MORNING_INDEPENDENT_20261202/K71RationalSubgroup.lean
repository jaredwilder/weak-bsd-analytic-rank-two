import K71Conjugation
/-! Identify the actual quadratic absolute Galois group with its subgroup
of the rational absolute Galois group on the same algebraic closure. -/
namespace GPT62Morning
noncomputable section
local instance : Fact (∀ r:ℚ,r^2≠(-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
def restrictQ71 : G71 →* GQ71 := AlgEquiv.restrictScalarsHom ℚ
def H71 : Subgroup GQ71 where
  carrier := {g | ∀ z:K71,g (algebraMap K71 L71 z)=algebraMap K71 L71 z}
  one_mem' z := rfl
  mul_mem' {g h} hg hh z := by
    change g (h (algebraMap K71 L71 z))=_
    rw [hh z,hg z]
  inv_mem' {g} hg z := by
    apply g.injective
    change g (g.symm (algebraMap K71 L71 z))=g (algebraMap K71 L71 z)
    rw [g.apply_symm_apply,hg z]

def liftH71 : G71 →* H71 where
  toFun g := ⟨restrictQ71 g,fun z => g.commutes z⟩
  map_one' := Subtype.ext (map_one restrictQ71)
  map_mul' g h := Subtype.ext (map_mul restrictQ71 g h)

def recoverH71 (g:H71) : G71 where
  __ := g.val.toRingEquiv
  commutes' z := g.property z

def H71Equiv : G71 ≃* H71 where
  toFun := liftH71
  invFun := recoverH71
  left_inv g := by ext x; rfl
  right_inv g := by apply Subtype.ext; ext x; rfl
  map_mul' := map_mul liftH71

theorem conj_not_in_H71 : complexConj71 ∉ H71 := by
  intro h
  obtain ⟨z,hz⟩ := conj_not_fixed_K71
  exact hz (h z)

theorem conj_inv71 : complexConj71⁻¹=complexConj71 := by
  calc
    _ = complexConj71⁻¹*1 := by rw [mul_one]
    _ = complexConj71⁻¹*(complexConj71*complexConj71) := by rw [conj_order_two]
    _ = complexConj71 := by group

theorem conj_normalizes_H71 (n:H71) :
    complexConj71*n.val*complexConj71⁻¹∈H71 := by
  intro z
  change complexConj71 (n.val (complexConj71.symm (algebraMap K71 L71 z)))=_
  have hi : complexConj71.symm=complexConj71 := conj_inv71
  rw [hi,conj_on_K71,n.property,conj_on_K71,star_star]

theorem genuine_inert_square (n:H71) :
    (squareElt H71 complexConj71 conj_normalizes_H71 n).val =
        (complexConj71*n.val)^2 :=
  squareElt_val H71 complexConj71 conj_order_two conj_normalizes_H71 n

theorem genuine_inert_outside (n:H71) : complexConj71*n.val∉H71 := by
  intro h
  apply conj_not_in_H71
  have hh := H71.mul_mem h (H71.inv_mem n.property)
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using hh
end
#print axioms H71Equiv
#print axioms conj_normalizes_H71
#print axioms genuine_inert_square
#print axioms genuine_inert_outside
end GPT62Morning
