import ActualK31SeedTest
import Mathlib
/-! Fixed-first-prime rank-three attack. Rather than searching for a
first prime killing each arbitrary Selmer test, choose a rational
Kummer test killing the chosen first-prime localization and ONE extra
exceptional scalar. The genuine rank-three quotient forces such a test.
This needs only one second-prime detection and one three-term
reciprocity equality. No claim of that arithmetic equality yet. -/
namespace BSDSeedSaturation
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic CrossCloseKummerFp CrossCloseKrull CrossCloseOdd CrossCloseHeegner31 CrossCloseSah
open groupCohomology
set_option maxHeartbeats 10000000
section Generic
variable {A V:Type} [AddCommGroup A] [AddCommGroup V] [Module (ZMod 3) V]

/-- At least 27 distinct Kummer classes guarantee a nonzero class
in the kernel of ANY pair of F3-valued linear constraints. -/
theorem rank_three_two_constraints
    (k:A→+ V) (hk:Function.Injective k) (h27:27≤Nat.card A)
    (l₁ l₂:V→ₗ[ZMod 3] ZMod 3) :
    ∃ x:A,k x≠0 ∧ l₁ (k x)=0 ∧ l₂ (k x)=0 := by
  let f:A→+ (ZMod 3 × ZMod 3) :=
    ((l₁.toAddMonoidHom).comp k).prod ((l₂.toAddMonoidHom).comp k)
  by_contra hn
  push Not at hn
  have hf:Function.Injective f := by
    intro x y he
    have hz : f (x-y)=0 := by rw [map_sub,he,sub_self]
    have h₁ : l₁ (k (x-y))=0 := congrArg Prod.fst hz
    have h₂ : l₂ (k (x-y))=0 := congrArg Prod.snd hz
    have hk0:k (x-y)=0 := by
      by_contra hh
      exact hn (x-y) hh h₁ h₂
    exact sub_eq_zero.mp (hk (by simpa only [map_zero] using hk0 : k (x-y)=k 0))
  have hc:=Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod,Nat.card_zmod] at hc
  norm_num at hc
  omega

end Generic
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq K31 := Classical.decEq _
local instance (priority := 2000) : Algebra K31 L31 := AlgebraicClosure.instAlgebra K31
local instance : DecidableEq L31 := Classical.decEq _
local instance : IsGalois K31 L31 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem actual_K31_nonzero_rational_test_kills_two_localizations
    (lp le:H G31 Geo31 3→ₗ[ZMod 3] ZMod 3) :
    ∃ x:QMW3, actualRationalKummer31 x≠0 ∧
      lp (actualRationalKummer31 x)=0 ∧
      le (actualRationalKummer31 x)=0 ∧
      actualRationalKummer31 x∈contClasses G31 Geo31 3 := by
  obtain ⟨x,hx,hp,he⟩:=rank_three_two_constraints
    actualRationalKummer31 actualRationalKummer31_injective rationalK31_card_lower lp le
  exact ⟨x,hx,hp,he,Kummer31_continuous (rationalK31Quotient x)⟩

/-- FIXED-first-prime sufficiency. A single given nonzero derived
class, a first localization, and a possible additional bad-place
localization suffice to obtain a contradiction IF genuine second-prime
detection and reciprocity with at most those two other terms hold.
No first-prime selection for every test or independent seed assumption.
The second-prime selection and reciprocity are still mathematical inputs. -/
theorem actual_K31_fixed_first_prime_contradiction
    {W P:Type} [AddCommGroup W] [Module (ZMod 3) W]
    (lp le:H G31 Geo31 3→ₗ[ZMod 3] ZMod 3)
    (lq:P→H G31 Geo31 3→ₗ[ZMod 3] ZMod 3)
    (mq:P→W→ₗ[ZMod 3] ZMod 3)
    (d:W) (hd:d≠0)
    (select₂ : ∀ x:QMW3, actualRationalKummer31 x≠0 →
       lp (actualRationalKummer31 x)=0 →
       le (actualRationalKummer31 x)=0 →
       ∃ q:P,lq q (actualRationalKummer31 x)≠0 ∧ mq q d≠0)
    (recip : ∀ (x:QMW3) (q:P), ∃ a b:ZMod 3,
       lp (actualRationalKummer31 x)*a +
       le (actualRationalKummer31 x)*b +
       lq q (actualRationalKummer31 x)*mq q d=0) :
    False := by
  obtain ⟨x,hx,hp,he,_⟩:=actual_K31_nonzero_rational_test_kills_two_localizations lp le
  obtain ⟨q,hq,hm⟩:=select₂ x hx hp he
  obtain ⟨a,b,hr⟩:=recip x q
  rw [hp,he,zero_mul,zero_mul,zero_add,zero_add] at hr
  exact mul_ne_zero hq hm hr

/-- A nonzero continuous derived class over K31 and any TWO scalar
constraints admit a genuine rational test class killing both
constraints, together with a finite normal coset detecting both
the test and the derived class. No test-point selection assumptions.
No assertion of arithmetic Frobenius or global reciprocity. -/
theorem actual_K31_fixed_first_prime_finite_detection
    (d:C31) (hd:H1π _ d≠0)
    (hdd:LocallyConstantMap G31 T (d:G31→T))
    (lp le:H G31 Geo31 3→ₗ[ZMod 3] ZMod 3) :
    ∃ (x:QMW3) (c:C31),
      H1π _ c=actualRationalKummer31 x ∧
      H1π _ c≠0 ∧
      lp (actualRationalKummer31 x)=0 ∧
      le (actualRationalKummer31 x)=0 ∧
      ∃ L:IntermediateField K31 L31,FiniteDimensional K31 L ∧ Normal K31 L ∧
      ∃ g:G31,∀ n∈L.fixingSubgroup,
        g*n∈actionKernel G31 T ∧ (c:G31→T) (g*n)≠0 ∧ (d:G31→T) (g*n)≠0 := by
  obtain ⟨x,hx,hp,he,hcont⟩:=actual_K31_nonzero_rational_test_kills_two_localizations lp le
  change actualRationalKummer31 x ∈ (contCocycles G31 Geo31 3).map (H1π R31).hom at hcont
  obtain ⟨c,hcc,hc⟩:=hcont
  change LocallyConstantMap G31 T (c:G31→T) at hcc
  have hc0 : H1π _ c≠0 := by
    change (H1π R31).hom c≠0
    rwa [hc]
  obtain ⟨L,hfin,hnorm,g,hg⟩:=
    CrossCloseFiniteLevel.simultaneous_finite_residual_coset (b:=B) (by norm_num)
      heegner_three_nonsquare c d hc0 hd hcc hdd
  exact ⟨x,c,hc,hc0,hp,he,L,hfin,hnorm,g,hg⟩

#print axioms rank_three_two_constraints
#print axioms actual_K31_nonzero_rational_test_kills_two_localizations
#print axioms actual_K31_fixed_first_prime_contradiction
#print axioms actual_K31_fixed_first_prime_finite_detection
end
end BSDSeedSaturation
