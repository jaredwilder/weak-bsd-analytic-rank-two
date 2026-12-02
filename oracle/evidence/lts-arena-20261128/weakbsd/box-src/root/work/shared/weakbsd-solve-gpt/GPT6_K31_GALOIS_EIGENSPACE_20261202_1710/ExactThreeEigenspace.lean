import QuadraticFixedModThree
import FearlessClose2605Final
import Mathlib
/-!
Full exact 3-primary arithmetic size, using genuine Mordell-Weil finite
generation, the verified E2605 rational rank three, and the proved
absence of K31 3-torsion. Unlike a lower bound, the invariant part
has *exactly* 27 elements.
-/
namespace BSDQuadraticFixed
open WeierstrassCurve WeierstrassCurve.Affine GPT6ActualAuxProduct
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
noncomputable section

/-- The factor 3^rank in the actual 3-quotient is an EXACT cardinality
if an f.g. abelian group has no nonzero 3-torsion. -/
theorem exact_card_mod_three_of_no_three_torsion
    (A:Type) [AddCommGroup A] [Module.Finite ℤ A]
    (h3:∀ P:A,3 • P=0→P=0) :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α:=A) 3).range) = 3^Module.finrank ℤ A := by
  let T:=Submodule.torsion ℤ A
  haveI : Finite T := Module.finite_of_fg_torsion T (Submodule.torsion_isTorsion)
  let f:T→+T := nsmulAddMonoidHom (α:=T) 3
  have hf:Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h3
    have hh := congrArg Subtype.val he
    change 3 • (x:A) = 3 • (y:A) at hh
    rw [nsmul_sub,hh,sub_self]
  have hs:Function.Surjective f := (Finite.injective_iff_surjective).mp hf
  let H := (nsmulAddMonoidHom (α:=A) 3).range
  have hsub:T.toAddSubgroup≤H := by
    intro x hx
    obtain ⟨Q,hQ⟩:=hs (⟨x,hx⟩:T)
    refine ⟨Q.val,?_⟩
    exact congrArg Subtype.val hQ
  have hh := index_range_nsmul_eq (A:=A) 3
  change H.index = H.relIndex T.toAddSubgroup*3^Module.finrank ℤ A at hh
  rw [AddSubgroup.relIndex_eq_one.mpr hsub,one_mul] at hh
  exact (AddSubgroup.index_eq_card H).symm.trans hh

local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq K31 := Classical.decEq _
abbrev E2605 := CrossCloseE2605.E

/-- The true E2605 rational rank-three group has no rational 3-torsion. -/
theorem E2605_no_rational_three_torsion (P:A31 E2605) (h:3 • P=0) : P=0 := by
  have hK : 3 • emb31 E2605 P=0 := by
    rw [←map_nsmul,h,map_zero]
  have h3 : ∀ Q : (E2605.baseChange K31).Point, 3 • Q=0→Q=0 := by
    have he : E2605.baseChange K31 = BSDSeedSaturation.E31.baseChange K31 :=
      BSDSeedSaturation.E31_rational_base_eq.trans BSDSeedSaturation.E31_base_self.symm
    cases he
    exact BSDSeedSaturation.actual_K31_no_three_torsion
  apply emb31_injective E2605
  exact h3 _ hK

/-- Actual 2605 has EXACTLY 27 mod-3 rational Mordell–Weil classes. -/
theorem E2605_mod_three_card_exact :
    Nat.card (AQ E2605)=27 := by
  haveI : Module.Finite ℤ (A31 E2605) := by
    change Module.Finite ℤ (E2605.baseChange ℚ).Point
    have hbase : E2605.baseChange ℚ=E2605 := by ext <;> simp
    haveI : E2605.IsElliptic := by
      change (FearlessSquarefreeAnalytic.W 2605).IsElliptic
      have he : FearlessSquarefreeAnalytic.W 2605 =
          (⟨0,0,0,-6786025,0⟩ : WeierstrassCurve ℚ) := by
        ext <;> norm_num [FearlessSquarefreeCoeff.EnQ]
      rw [he]
      infer_instance
    rw [hbase]
    exact _root_.mordell_weil_Q E2605
  have hr:Module.finrank ℤ (A31 E2605)=3 := by
    exact FearlessClose2605Final.rank_exact
  rw [exact_card_mod_three_of_no_three_torsion _ E2605_no_rational_three_torsion,hr]
  decide

/-- The ACTUAL Galois invariant quotient over Q(sqrt(-31)) consists
of exactly 27 elements, and it is all rational. -/
theorem E2605_K31_invariant_exact_27 :
    Nat.card {x:BQ E2605 // sigmaQuot E2605 x=x}=27 := by
  let f:AQ E2605→{x:BQ E2605 // sigmaQuot E2605 x=x} := fun x =>
    ⟨quotientEmb31 E2605 x,sigmaQuot_rational E2605 x⟩
  have hf:Function.Injective f := by
    intro x y he
    exact quotientEmb31_injective E2605 (congrArg Subtype.val he)
  have hs:Function.Surjective f := by
    intro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := (sigmaQuot_fixed_iff_rational E2605 x).mp hx
    exact ⟨y,Subtype.ext hy⟩
  have he:Nat.card (AQ E2605) = Nat.card {x:BQ E2605 // sigmaQuot E2605 x=x} :=
    Nat.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)
  exact he.symm.trans E2605_mod_three_card_exact

#print axioms exact_card_mod_three_of_no_three_torsion
#print axioms E2605_no_rational_three_torsion
#print axioms E2605_mod_three_card_exact
#print axioms E2605_K31_invariant_exact_27
end
end BSDQuadraticFixed
