import SelectedAction
import K71TrueAffineField
import ArbitraryLargeRationalPrimes
/-! True selected real rational Kummer classes + actual finite Galois
number field + arithmetic rational prime: retain Kummer scalar
coordinates of the precise absolute-Galois LIFT, not merely order 6. -/
namespace BSDCyclo
open GPT62Morning GPT62GeneralFrob CrossCloseKrull CrossCloseSah groupCohomology
open NumberField IntermediateField GPT62Cyclic
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (c d:CH71)
variable [hcc:Fact (LocallyConstantMap H71 VQ71 (evalFun c))]
         [hdd:Fact (LocallyConstantMap H71 VQ71 (evalFun d))]
local instance ffinite : FiniteDimensional ℚ (K71AffineField c d) :=
    K71AffineField_finite c d hcc.out hdd.out
local instance fgalois : IsGalois ℚ (K71AffineField c d) :=
    K71AffineField_galois c d hcc.out hdd.out
local instance fnormal : Normal ℚ (K71AffineField c d) :=
    (K71AffineField_galois c d hcc.out hdd.out).to_normal
local instance fnum : NumberField (K71AffineField c d) :=
    NumberField.of_module_finite ℚ _
include hcc hdd

/-- The selected finite Galois Frobenius automorphism comes from
an ACTUAL g in Gal(Qbar/Q) with 3-Kummer square evaluation 1 and 0.
For every B there is an honest prime p>B of the original Z with
Frobenius σ or σ^-1 and genuine unramified prime ideal of O(E). -/
theorem rational_prime_seed_test_action
    (hc:H1π _ c ∉ Submodule.span (ZMod 3) ({H1π _ d}:Set _))
    (hd:H1π _ d≠0)
    (s:ZMod 3) (hs:s*s=1)
    (hcpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun c (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun c n))
    (hdpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun d (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun d n))
    (l:VQ71→ₗ[ZMod 3] ZMod 3) (hl:l≠0)
    (heig:∀ P:VQ71,l (complexConj71 • P)=s*l P) :
    ∃ (g:GQ71) (hg2:g^2∈H71)
      (σ:(K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d)),
        g∉H71 ∧
        (∀ t:VQ71,g • t = complexConj71 • t) ∧
        (⟨g^2,hg2⟩:H71)∈actionKernel H71 VQ71 ∧
        l (evalFun c (⟨g^2,hg2⟩:H71))=1 ∧
        l (evalFun d (⟨g^2,hg2⟩:H71))=0 ∧
        (∀ x : K71AffineField c d,
          ((σ x : K71AffineField c d) : L71) = g (x : L71)) ∧
        orderOf σ=6 ∧
        (∀ B:ℕ, ∃ (p:ℕ) (I:Ideal (O (K71AffineField c d))),
          p.Prime ∧ B<p ∧ I.IsPrime ∧
          I.under ℤ=Ideal.span {(p:ℤ)} ∧
          (IsArithFrobAt ℤ σ I ∨ IsArithFrobAt ℤ σ⁻¹ I)) := by
  obtain ⟨g,hg2,hout,hact,hker,hseed,htest,horder⟩ :=
    selected_kernel_square_seed_action c d hc hd s hs hcpar hdpar l hl heig
  let N := rationalAffineCore H71 c d
  letI : N.Normal := rationalAffineCore_normal H71 c d
  let C : ClosedSubgroup GQ71 :=
    ⟨N,N.isClosed_of_isOpen (actual_K71_affine_normal_core_open c d hcc.out hdd.out)⟩
  let σ : (K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d) :=
    (InfiniteGalois.normalAutEquivQuotient C) (QuotientGroup.mk' N g)
  have hσ : orderOf σ=6 :=
    (InfiniteGalois.normalAutEquivQuotient C).orderOf_eq
      (QuotientGroup.mk' N g) |>.trans horder
  haveI : Normal ℚ (K71AffineField c d) :=
    (K71AffineField_galois c d hcc.out hdd.out).to_normal
  letI : Normal ℚ (IntermediateField.fixedField N) := by
    change Normal ℚ (K71AffineField c d)
    infer_instance
  have hrestrictEq : σ = (AlgEquiv.restrictNormalHom (K71AffineField c d)) g := by
    change (InfiniteGalois.normalAutEquivQuotient C) (QuotientGroup.mk' N g) =
      (AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) g
    exact InfiniteGalois.normalAutEquivQuotient_apply C g
  have hrestrict : ∀ x : K71AffineField c d,
      ((σ x : K71AffineField c d) : L71) = g (x : L71) := by
    intro x
    rw [hrestrictEq]
    change (((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) g) x : L71) = g (x : L71)
    exact AlgEquiv.restrictNormalHom_apply (IntermediateField.fixedField N) g x
  refine ⟨g,hg2,σ,hout,hact,hker,hseed,htest,hrestrict,hσ,?_⟩
  exact fun B => arbitrarily_large_actual_rational_frobenius_prime
    (K71AffineField c d) σ hσ B

#print axioms rational_prime_seed_test_action
end
end BSDCyclo
