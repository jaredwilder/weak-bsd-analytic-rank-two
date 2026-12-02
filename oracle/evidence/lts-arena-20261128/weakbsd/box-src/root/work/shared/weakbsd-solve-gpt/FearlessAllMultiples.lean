import E13D
import GPTConsolidated05
/-! Exact finite descent rank identity, strengthening Claude B1's lower bound. -/
namespace FearlessAllMultiples
open scoped Classical
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

theorem finite_index_exact (A : Type) [AddCommGroup A] [Finite A] (n:ℕ) :
    Nat.card (A ⧸ (zsmulAddGroupHom (α := A) (n:ℤ)).range) =
      Nat.card (zsmulAddGroupHom (α := A) (n:ℤ)).ker := by
  let f := zsmulAddGroupHom (α := A) (n:ℤ)
  have h1 : Nat.card A = Nat.card f.ker * Nat.card f.range := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker).trans (mul_comm _ _)
  have h2 : Nat.card A = Nat.card (A ⧸ f.range) * Nat.card f.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  rw [h1] at h2
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h2).symm

theorem index_exact (A : Type) [AddCommGroup A] [Module.Finite ℤ A] (n : ℕ) (hn : n ≠ 0) :
    Nat.card (A ⧸ (zsmulAddGroupHom (α := A) (n:ℤ)).range) =
      n ^ Module.finrank ℤ A * Nat.card (zsmulAddGroupHom (α := A) (n:ℤ)).ker := by
  let T := Submodule.torsion ℤ A
  let H := (nsmulAddMonoidHom (α := A) n).range
  haveI : Finite T := Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  have heq : H = (zsmulAddGroupHom (α := A) (n:ℤ)).range := by
    ext x; simp [H,AddMonoidHom.mem_range,zsmulAddGroupHom_apply,nsmulAddMonoidHom_apply,natCast_zsmul]
  have hs : H.addSubgroupOf T.toAddSubgroup = (zsmulAddGroupHom (α := T) (n:ℤ)).range := by
    ext x
    constructor
    · intro hx
      change (x:A) ∈ H at hx
      rw [heq] at hx
      obtain ⟨y,hy⟩ := hx
      have hy' : (n:ℤ) • y = (x:A) := hy
      have hxT : (x:A) ∈ T := x.property
      obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp hxT
      have hyT : y ∈ T := by
        apply (Submodule.mem_torsion_iff _).mpr
        have hane : (a:ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
        refine ⟨⟨(a:ℤ)*n,mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hane (by exact_mod_cast hn))⟩,?_⟩
        change ((a:ℤ)*n) • y = 0
        rw [mul_smul,hy']
        exact ha
      exact ⟨⟨y,hyT⟩,Subtype.ext hy'⟩
    · rintro ⟨y,hy⟩
      change (x:A) ∈ H
      rw [heq]
      exact ⟨y,congrArg Subtype.val hy⟩
  have hc : H.relIndex T.toAddSubgroup =
      Nat.card (zsmulAddGroupHom (α := T) (n:ℤ)).ker := by
    unfold AddSubgroup.relIndex
    rw [hs]
    exact finite_index_exact T n
  have hcard : Nat.card (zsmulAddGroupHom (α := T) (n:ℤ)).ker =
      Nat.card (zsmulAddGroupHom (α := A) (n:ℤ)).ker := by
    apply Nat.card_congr
    refine
      { toFun := fun x => ⟨x.1,congrArg Subtype.val x.property⟩
        invFun := fun x => ⟨⟨x,?_⟩,Subtype.ext x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    apply (Submodule.mem_torsion_iff _).mpr
    exact ⟨⟨(n:ℤ),mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn)⟩,x.property⟩
  have h := index_range_nsmul_eq (A := A) n
  change H.index = H.relIndex T.toAddSubgroup * n ^ Module.finrank ℤ A at h
  rw [hc,hcard,heq] at h
  exact h.trans (mul_comm _ _)

#print axioms index_exact
end FearlessAllMultiples
