import Mathlib
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
/-! The Kummer construction in actual Mathlib H¹, for a group acting
by additive automorphisms. No Selmer or reciprocity hypothesis here.
Division existence and rational descent are separate arithmetic inputs. -/
namespace CrossCloseKummerFp
open groupCohomology
variable (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A]

def fixed : AddSubgroup A where
  carrier := {x | ∀ g : G, g • x = x}
  zero_mem' := by intro g; simp
  add_mem' := by intro a b ha hb g; rw [smul_add,ha g,hb g]
  neg_mem' := by intro a ha g; rw [smul_neg,ha g]

def torsion (p : ℕ) : AddSubgroup A := (nsmulAddMonoidHom (α:=A) p).ker

variable {G A}
theorem action_nsmul (g : G) (p : ℕ) (x : A) :
    g • (p • x) = p • (g • x) :=
  map_nsmul (DistribSMul.toAddMonoidHom A g) p x

instance torsionAction (p : ℕ) : DistribMulAction G (torsion A p) where
  smul g x := ⟨g • x.val, by
    change p • (g • x.val) = 0
    rw [← action_nsmul]
    have h : p • x.val = 0 := x.property
    rw [h,smul_zero]⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)

instance torsionZMod (p : ℕ) : Module (ZMod p) (torsion A p) :=
  AddCommGroup.zmodModule (fun x => Subtype.ext x.property)

instance torsionZModComm (p : ℕ) : SMulCommClass G (ZMod p) (torsion A p) where
  smul_comm g n x := ZMod.map_smul (DistribSMul.toAddMonoidHom (torsion A p) g) n x

variable (G A)
noncomputable def H (p : ℕ) :=
  H1 (Rep.ofDistribMulAction (ZMod p) G (torsion A p))

variable {G A}
def cocycle (p : ℕ) (Q : A) (hQ : p • Q ∈ fixed G A) :
    cocycles₁ (Rep.ofDistribMulAction (ZMod p) G (torsion A p)) := by
  let f : G → torsion A p := fun g => ⟨g • Q - Q, by
    change p • (g • Q-Q) = 0
    rw [nsmul_sub,← action_nsmul]
    exact sub_eq_zero.mpr (hQ g)⟩
  apply cocyclesOfIsCocycle₁ (f:=f)
  intro g h
  apply Subtype.ext
  change (g*h) • Q-Q = g • (h • Q-Q)+(g • Q-Q)
  rw [mul_smul,smul_sub]
  abel

noncomputable def klass (p : ℕ) (Q : A) (hQ : p • Q ∈ fixed G A) :
    H G A p :=
  H1π (Rep.ofDistribMulAction (ZMod p) G (torsion A p)) (cocycle p Q hQ)

theorem cocycle_val (p : ℕ) (Q : A) (hQ : p • Q ∈ fixed G A) (g : G) :
    ((cocycle p Q hQ : G → torsion A p) g).val = g • Q-Q := rfl

/-- Two lifts define equal classes exactly when their p-multiples
differ by p times a fixed element. The actual H¹ equality is used. -/
theorem klass_eq_iff (p : ℕ) (Q R : A)
    (hQ : p • Q ∈ fixed G A) (hR : p • R ∈ fixed G A) :
    klass p Q hQ = klass p R hR ↔
      ∃ U ∈ fixed G A, p • U = p • Q - p • R := by
  change H1π _ (cocycle p Q hQ) = H1π _ (cocycle p R hR) ↔ _
  rw [H1π_eq_iff]
  constructor
  · intro h
    obtain ⟨T,hT⟩ := isCoboundary₁_of_mem_coboundaries₁ (k:=ZMod p) (A:=torsion A p) _ h
    refine ⟨Q-R-T.val,?_,?_⟩
    · intro g
      have hh := congrArg Subtype.val (hT g)
      change g • T.val - T.val = (g • Q-Q)-(g • R-R) at hh
      rw [smul_sub,smul_sub]
      apply eq_of_sub_eq_zero
      calc
        _ = ((g • Q-Q)-(g • R-R)) - (g • T.val - T.val) := by abel
        _ = 0 := by rw [hh,sub_self]
    · have ht : p • T.val = 0 := T.property
      rw [nsmul_sub,nsmul_sub,ht,sub_zero]
  · rintro ⟨U,hU,hp⟩
    let T : torsion A p := ⟨Q-R-U,by
      change p • (Q-R-U) = 0
      rw [nsmul_sub,nsmul_sub,hp,sub_self]⟩
    have hh : IsCoboundary₁ (G:=G) (A:=torsion A p) ((cocycle p Q hQ : G → torsion A p) -
        (cocycle p R hR : G → torsion A p)) := by
      refine ⟨T,fun g => ?_⟩
      apply Subtype.ext
      change g • (Q-R-U)-(Q-R-U) = (g • Q-Q)-(g • R-R)
      rw [smul_sub,smul_sub,hU g]
      abel
    exact (coboundariesOfIsCoboundary₁ (k:=ZMod p) hh).property

#print axioms klass_eq_iff
end CrossCloseKummerFp
