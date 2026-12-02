import ArbitraryLargeRationalPrimes
import K71ActualFiniteOrderSix
/-! True NATURAL rational primes in the exact finite Galois field
constructed from K71 rational Mordell--Weil Kummer classes: genuine
primitive ideals over literal Z, with arithmetic Frobenius g or g^-1.
No Chebotarev premise, no postulated finite group or prime. -/
namespace GPT62GeneralFrob
open NumberField GPT62Cyclic GPT62Morning CrossCloseKrull CrossCloseSah groupCohomology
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
local instance ffiniteNat : FiniteDimensional ℚ (K71AffineField c d) :=
  K71AffineField_finite c d hcc.out hdd.out
local instance fgaloisNat : IsGalois ℚ (K71AffineField c d) :=
  K71AffineField_galois c d hcc.out hdd.out
local instance fnumberfieldNat : NumberField (K71AffineField c d) :=
  NumberField.of_module_finite ℚ _
include hcc hdd

/-- Genuine arithmetic p in N, unbounded, over the REAL field cut out
by the two actual continuous mod-3 Kummer cocycles. -/
theorem actual_K71_nat_prime_frobenius_arbitrarily_large
    (hc:H1π _ c ∉ Submodule.span (ZMod 3) ({H1π _ d}:Set _))
    (hd:H1π _ d≠0)
    (s:ZMod 3) (hs:s*s=1)
    (hcpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun c (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun c n))
    (hdpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun d (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun d n))
    (l:VQ71→ₗ[ZMod 3] ZMod 3) (hl:l≠0)
    (heig:∀ P:VQ71,l (complexConj71 • P)=s*l P)
    (B:ℕ) :
    ∃ (g:(K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d)) (hg:orderOf g=6),
      ∃ (r:ℕ) (Q:Ideal (O (K71AffineField c d))),
        r.Prime ∧ B<r ∧ Q.IsPrime ∧
          Q.under ℤ = Ideal.span {(r:ℤ)} ∧
          (IsArithFrobAt ℤ g Q ∨ IsArithFrobAt ℤ g⁻¹ Q) := by
  obtain ⟨g,hg⟩ := actual_K71_finite_field_order_six c d hc hd
     hcc.out hdd.out s hs hcpar hdpar l hl heig
  exact ⟨g,hg,arbitrarily_large_actual_rational_frobenius_prime
      (K71AffineField c d) g hg B⟩

#print axioms actual_K71_nat_prime_frobenius_arbitrarily_large
end
end GPT62GeneralFrob
