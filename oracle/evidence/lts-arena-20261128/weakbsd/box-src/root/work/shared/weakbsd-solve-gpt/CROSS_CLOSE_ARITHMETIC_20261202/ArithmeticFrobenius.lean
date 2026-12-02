import ConjEigen
import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.RamificationInertia.Galois
/-! Genuine arithmetic Frobenius realization interface. Conjugacy of the
Frobenius in a finite normal field can be changed to exact equality by
moving the prime, not by changing the prescribed residual class.
Chebotarev existence with avoidance is still an explicit premise. -/
namespace CrossCloseArithmetic
open NumberField
open scoped Pointwise
section Generic
variable {R S G:Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Group G] [MulSemiringAction G S] [SMulCommClass G R S]

theorem exact_frob_of_conj (P:Ideal S) [P.IsPrime] (g h:G)
    (hf:IsArithFrobAt R g P) (hc:IsConj g h) :
    ∃ Q:Ideal S,Q.IsPrime ∧ Q.under R=P.under R ∧ IsArithFrobAt R h Q := by
  obtain ⟨t,ht⟩:=isConj_iff.mp hc
  refine ⟨t • P,?_ ,Ideal.under_smul R P t,?_⟩
  · rw [Ideal.pointwise_smul_eq_comap]
    infer_instance
  · rw [←ht]
    exact hf.conj t
end Generic

open GPT62Morning CrossCloseMorning CrossCloseSah CrossCloseKrull groupCohomology
noncomputable section
local instance : Fact (∀ r:ℚ,r^2≠(-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev EType := IntermediateField ℚ L71

def frobRealizes (E:EType) [Normal ℚ E] (g:GQ71) (Q:Ideal (𝓞 E)) : Prop :=
  IsArithFrobAt ℤ (AlgEquiv.restrictNormalHom E g) Q

/-- The arithmetic prime realization that remains to be formalized.
This is the actual Mathlib arithmetic Frobenius predicate on integer rings. -/
def PrimeRealization : Prop :=
  ∀ (E:EType) [FiniteDimensional ℚ E] [Normal ℚ E]
    (g:GQ71) (B:ℕ),
    ∃ (p:ℕ) (Q:Ideal (𝓞 E)) (f:E ≃ₐ[ℚ] E),
      p.Prime ∧ B<p ∧ Q.IsPrime ∧
      Q.under ℤ=Ideal.span {(p:ℤ)} ∧
      IsArithFrobAt ℤ f Q ∧ IsConj f (AlgEquiv.restrictNormalHom E g)

theorem exact_arithmetic_prime (h:PrimeRealization) (E:EType)
    [FiniteDimensional ℚ E] [Normal ℚ E] (g:GQ71) (B:ℕ) :
    ∃ (p:ℕ) (Q:Ideal (𝓞 E)),p.Prime ∧ B<p ∧ Q.IsPrime ∧
      Q.under ℤ=Ideal.span {(p:ℤ)} ∧ frobRealizes E g Q := by
  obtain ⟨p,Q,f,hp,hB,hQ,hunder,hf,hconj⟩:=h E g B
  letI : Q.IsPrime := hQ
  obtain ⟨P,hP,hunder',hF⟩:=exact_frob_of_conj (R:=ℤ) Q f (AlgEquiv.restrictNormalHom E g) hf hconj
  exact ⟨p,P,hp,hB,hP,hunder'.trans hunder,hF⟩

theorem coset_from_same_restriction (E:EType) [Normal ℚ E] (g h:GQ71)
    (he:AlgEquiv.restrictNormalHom E h=AlgEquiv.restrictNormalHom E g) :
    ∃ q∈E.fixingSubgroup,h=g*q := by
  let q:=g⁻¹*h
  have hq : q∈E.fixingSubgroup := by
    have hk := @IntermediateField.restrictNormalHom_ker ℚ L71 _ _ _ E (inferInstance : Normal ℚ E)
    rw [←hk]
    change AlgEquiv.restrictNormalHom E q=1
    rw [show q=g⁻¹*h from rfl,map_mul,map_inv,he,inv_mul_cancel]
  exact ⟨q,hq,by simp [q,mul_assoc]⟩

/-- The selected coset can now be realized at a genuine arithmetic prime
with arbitrary finite exclusion bound, once Chebotarev is supplied. Every
lift of its exact finite Frobenius has the required scalar evaluations. -/
theorem actual_prime_seed_test
    (cheb:PrimeRealization) (B:ℕ)
    (c d:CH71)
    (hc:H1π _ c ∉ Submodule.span (ZMod 3) ({H1π _ d}:Set _))
    (hd:H1π _ d≠0)
    (hcc:LocallyConstantMap H71 VQ71 (evalFun c))
    (hdd:LocallyConstantMap H71 VQ71 (evalFun d))
    (s:ZMod 3) (hs:s*s=1)
    (hcpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun c (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun c n))
    (hdpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun d (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun d n)) :
    ∃ (l:VQ71→ₗ[ZMod 3] ZMod 3),l≠0 ∧
      ∃ (E:EType) (hf:FiniteDimensional ℚ E) (hn:Normal ℚ E),
      ∃ (p:ℕ) (Q:Ideal (𝓞 E)) (g:GQ71),
        p.Prime ∧ B<p ∧ Q.IsPrime ∧ Q.under ℤ=Ideal.span {(p:ℤ)} ∧
        @frobRealizes E hn g Q ∧
        ∀ h:GQ71, @frobRealizes E hn h Q →
          @AlgEquiv.restrictNormalHom ℚ _ L71 _ _ E _ _ _ _ hn h=
            @AlgEquiv.restrictNormalHom ℚ _ L71 _ _ E _ _ _ _ hn g →
          h∉H71 ∧ ∃ he:h^2∈H71,
          (⟨h^2,he⟩:H71)∈actionKernel H71 VQ71 ∧
          l (evalFun c ⟨h^2,he⟩)=1 ∧ l (evalFun d ⟨h^2,he⟩)=0 := by
  obtain ⟨l,hl,E,hf,hn,g,hg,hcoset⟩ :=
    finite_coset_inert_square_actual_eigen c d hc hd hcc hdd s hs hcpar hdpar
  letI : FiniteDimensional ℚ E := hf
  letI : Normal ℚ E := hn
  obtain ⟨p,Q,hp,hB,hQ,hunder,hF⟩:=exact_arithmetic_prime cheb E g B
  refine ⟨l,hl,E,hf,hn,p,Q,g,hp,hB,hQ,hunder,hF,?_⟩
  intro h _ he
  obtain ⟨q,hq,rfl⟩:=coset_from_same_restriction E g h he
  exact hcoset q hq

#print axioms exact_frob_of_conj
#print axioms exact_arithmetic_prime
#print axioms coset_from_same_restriction
#print axioms actual_prime_seed_test
end
end CrossCloseArithmetic
