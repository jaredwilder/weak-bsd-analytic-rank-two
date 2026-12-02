import E13D
import GPTConsolidated05
/-! Exact finite descent rank identity, strengthening Claude B1's lower bound. -/
namespace FearlessRankCount
open scoped Classical
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

theorem two_index_exact (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    Nat.card (A ⧸ (zsmulAddGroupHom (α := A) 2).range) =
      2 ^ Module.finrank ℤ A * Nat.card (zsmulAddGroupHom (α := A) 2).ker := by
  let T := Submodule.torsion ℤ A
  let H := (nsmulAddMonoidHom (α := A) 2).range
  haveI : Finite T := Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  have heq : H = (zsmulAddGroupHom (α := A) 2).range := by
    ext x; simp [H,AddMonoidHom.mem_range,zsmulAddGroupHom_apply,nsmulAddMonoidHom_apply,two_zsmul,two_nsmul]
  have hs : H.addSubgroupOf T.toAddSubgroup = (zsmulAddGroupHom (α := T) 2).range := by
    ext x
    constructor
    · intro hx
      change (x:A) ∈ H at hx
      rw [heq] at hx
      obtain ⟨y,hy⟩ := hx
      have hy' : (2:ℤ) • y = (x:A) := hy
      have hxT : (x:A) ∈ T := x.property
      obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp hxT
      have hyT : y ∈ T := by
        apply (Submodule.mem_torsion_iff _).mpr
        have hane : (a:ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
        refine ⟨⟨(a:ℤ)*2,mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hane (by norm_num))⟩,?_⟩
        change ((a:ℤ)*2) • y = 0
        rw [mul_smul,hy']
        exact ha
      exact ⟨⟨y,hyT⟩,Subtype.ext hy'⟩
    · rintro ⟨y,hy⟩
      change (x:A) ∈ H
      rw [heq]
      exact ⟨y,congrArg Subtype.val hy⟩
  have hc : H.relIndex T.toAddSubgroup =
      Nat.card (zsmulAddGroupHom (α := T) 2).ker := by
    unfold AddSubgroup.relIndex
    rw [hs]
    exact B1.card_quot_two_eq_card_ker T
  have hcard : Nat.card (zsmulAddGroupHom (α := T) 2).ker =
      Nat.card (zsmulAddGroupHom (α := A) 2).ker := by
    apply Nat.card_congr
    refine
      { toFun := fun x => ⟨x.1,congrArg Subtype.val x.property⟩
        invFun := fun x => ⟨⟨x,?_⟩,Subtype.ext x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    apply (Submodule.mem_torsion_iff _).mpr
    exact ⟨⟨2,by norm_num⟩,x.property⟩
  have h := index_range_nsmul_eq (A := A) 2
  change H.index = H.relIndex T.toAddSubgroup * 2 ^ Module.finrank ℤ A at h
  rw [hc,hcard,heq] at h
  exact h.trans (mul_comm _ _)

#print axioms two_index_exact
end FearlessRankCount
