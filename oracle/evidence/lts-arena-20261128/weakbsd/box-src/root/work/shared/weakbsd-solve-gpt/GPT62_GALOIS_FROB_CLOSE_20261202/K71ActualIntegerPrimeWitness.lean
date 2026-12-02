import RationalIntegerFrob
import K71ActualPrimeWitness
/-! True arbitrary-large integer-base arithmetic Frobenius primes in
actual finite rational K71 affine Kummer Galois field. The residue
cardinality ℤ versus O(Q) is fully proved by a genuine ring equivalence.
No Chebotarev premise, no postulated finite group. -/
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
local instance field_finite_int : FiniteDimensional ℚ (K71AffineField c d) :=
  K71AffineField_finite c d hcc.out hdd.out
local instance field_galois_int : IsGalois ℚ (K71AffineField c d) :=
  K71AffineField_galois c d hcc.out hdd.out
local instance field_numberField_int : NumberField (K71AffineField c d) :=
  NumberField.of_module_finite ℚ _
include hcc hdd

/-- The selected explicit rational Galois field yields infinitely large
prime ideals carrying arithmetic Frobenius over literal Z, EXACTLY the
prime-reduction base needed for the global Kolyvagin descent. -/
theorem actual_K71_true_integer_prime_arb_large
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
      ∃ (p:P (K (K71AffineField c d) g)) (q:P (K71AffineField c d)),
        B < Ideal.absNorm p.asIdeal ∧
        p.asIdeal.inertiaDeg (O ℚ) = 1 ∧
        p.asIdeal.ramificationIdxIn (O (K71AffineField c d)) = 1 ∧
        q.asIdeal.under (O (K (K71AffineField c d) g)) = p.asIdeal ∧
        (IsArithFrobAt ℤ g q.asIdeal ∨
        IsArithFrobAt ℤ g⁻¹ q.asIdeal) := by
  obtain ⟨g,hg,p,q,hB,hdeg,hr,hunder,hf⟩ :=
    actual_K71_order_six_arbitrarily_large_prime c d hc hd s hs
      hcpar hdpar l hl heig B
  refine ⟨g,hg,p,q,hB,hdeg,hr,hunder,?_⟩
  rcases hf with hf | hf
  · exact Or.inl (true_integer_frobenius_of_rational (K71AffineField c d) q.asIdeal g hf)
  · exact Or.inr (true_integer_frobenius_of_rational (K71AffineField c d) q.asIdeal g⁻¹ hf)

#print axioms actual_K71_true_integer_prime_arb_large
end
end GPT62GeneralFrob
