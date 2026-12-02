import FiniteTriplingGroup
/-! Exact finite-field Kummer identification through one Frobenius
evaluation. First prove it for an additive endomorphism fixing p-torsion;
then specialize to the actual curve over the algebraic closure. -/
namespace CrossCloseArithmetic
open CrossCloseKummerFp
section Generic
variable {A:Type} [AddCommGroup A] (T:A→+A) (p:ℕ)
def fixedEnd : AddSubgroup A where
  carrier := {x | T x=x}
  zero_mem' := map_zero _
  add_mem' := by intro x y hx hy; change T x=x at hx; change T y=y at hy; change T (x+y)=x+y; rw [map_add,hx,hy]
  neg_mem' := by intro x hx; change T x=x at hx; change T (-x)= -x; rw [map_neg,hx]

variable (hdiv:∀ P:A,∃ Q:A,p • Q=P)
variable (hfix:∀ x:A,p • x=0→T x=x)
noncomputable def liftPoint (P:fixedEnd T) : A := (hdiv P.val).choose
theorem liftPoint_spec (P:fixedEnd T) : p • liftPoint T p hdiv P=P.val := (hdiv P.val).choose_spec
def delta (P:fixedEnd T) (Q:A) (hQ:p • Q=P.val) : torsion A p :=
  ⟨T Q-Q,by
    change p • (T Q-Q)=0
    rw [nsmul_sub,←map_nsmul,hQ,show T P.val=P.val from P.property,sub_self]⟩
include hfix in
theorem delta_independent (P:fixedEnd T) (Q R:A) (hQ:p • Q=P.val) (hR:p • R=P.val) :
    delta T p P Q hQ=delta T p P R hR := by
  have hh : p • (Q-R)=0 := by rw [nsmul_sub,hQ,hR,sub_self]
  have hf:=hfix (Q-R) hh
  rw [map_sub] at hf
  apply Subtype.ext
  change T Q-Q=T R-R
  calc
    T Q-Q = (T Q-T R)+(T R-Q) := by abel
    _ = T R-R := by rw [hf]; abel

noncomputable def evalFixed : fixedEnd T →+ torsion A p where
  toFun P:=delta T p P (liftPoint T p hdiv P) (liftPoint_spec T p hdiv P)
  map_zero' := by
    change delta T p 0 (liftPoint T p hdiv 0) _=0
    rw [delta_independent T p hfix _ _ 0 _ (by simp)]
    apply Subtype.ext
    change T 0-0=0
    simp
  map_add' P R := by
    change delta T p (P+R) (liftPoint T p hdiv (P+R)) _=_
    have hQ : p • (liftPoint T p hdiv P+liftPoint T p hdiv R)=(P+R).val := by
      rw [nsmul_add,liftPoint_spec,liftPoint_spec]
      rfl
    rw [delta_independent T p hfix _ _ _ _ hQ]
    apply Subtype.ext
    change T (liftPoint T p hdiv P+liftPoint T p hdiv R)-
      (liftPoint T p hdiv P+liftPoint T p hdiv R)=
      (T (liftPoint T p hdiv P)-liftPoint T p hdiv P)+(T (liftPoint T p hdiv R)-liftPoint T p hdiv R)
    rw [map_add]
    abel

theorem evalFixed_zero_iff (P:fixedEnd T) :
    evalFixed T p hdiv hfix P=0 ↔
      P∈(nsmulAddMonoidHom (α:=fixedEnd T) p).range := by
  constructor
  · intro h
    have hh:=congrArg Subtype.val h
    change T (liftPoint T p hdiv P)-liftPoint T p hdiv P=0 at hh
    refine ⟨⟨liftPoint T p hdiv P,sub_eq_zero.mp hh⟩,Subtype.ext (liftPoint_spec T p hdiv P)⟩
  · rintro ⟨Q,hQ⟩
    have he:p • Q.val=P.val:=congrArg Subtype.val hQ
    change delta T p P (liftPoint T p hdiv P) (liftPoint_spec T p hdiv P)=0
    rw [delta_independent T p hfix _ _ Q.val _ he]
    apply Subtype.ext
    change T Q.val-Q.val=0
    exact sub_eq_zero.mpr Q.property

noncomputable def finiteKummer :
    (fixedEnd T ⧸ (nsmulAddMonoidHom (α:=fixedEnd T) p).range) →+ torsion A p :=
  QuotientAddGroup.lift _ (evalFixed T p hdiv hfix)
    (fun P hP => (evalFixed_zero_iff T p hdiv hfix P).mpr hP)

theorem finiteKummer_injective : Function.Injective (finiteKummer T p hdiv hfix) := by
  intro x y h
  obtain ⟨P,rfl⟩:=QuotientAddGroup.mk_surjective x
  obtain ⟨Q,rfl⟩:=QuotientAddGroup.mk_surjective y
  change evalFixed T p hdiv hfix P=evalFixed T p hdiv hfix Q at h
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply (evalFixed_zero_iff T p hdiv hfix _).mp
  rw [map_sub,h,sub_self]

def fixedTorsionEquiv :
    torsion (fixedEnd T) p ≃ torsion A p where
  toFun x:=⟨x.val.val,congrArg Subtype.val x.property⟩
  invFun x:=⟨⟨x.val,hfix x.val x.property⟩,Subtype.ext x.property⟩
  left_inv x:=rfl
  right_inv x:=rfl

theorem finiteKummer_bijective [Finite (fixedEnd T)] :
    Function.Bijective (finiteKummer T p hdiv hfix) := by
  let f:=nsmulAddMonoidHom (α:=fixedEnd T) p
  letI : Finite (torsion A p) := Finite.of_injective _ (fixedTorsionEquiv T p hfix).symm.injective
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨finiteKummer_injective T p hdiv hfix,?_⟩
  change Nat.card (fixedEnd T ⧸ f.range)=Nat.card (torsion A p)
  rw [←AddSubgroup.index_eq_card,←Nat.card_congr (fixedTorsionEquiv T p hfix)]
  change f.range.index=Nat.card f.ker
  have ha:=f.range.index_mul_card
  have hb:=f.ker.index_mul_card
  rw [AddSubgroup.index_ker] at hb
  have hc : f.range.index*Nat.card f.range=Nat.card f.ker*Nat.card f.range := by
    rw [ha,Nat.mul_comm, hb]
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hc

#print axioms finiteKummer_injective
#print axioms finiteKummer_bijective
end Generic
end CrossCloseArithmetic
