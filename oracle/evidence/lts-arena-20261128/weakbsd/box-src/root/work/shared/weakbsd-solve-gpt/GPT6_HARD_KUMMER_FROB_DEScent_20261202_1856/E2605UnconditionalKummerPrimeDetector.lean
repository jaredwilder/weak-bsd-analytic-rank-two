import K71TrueArithmeticFrobSeed
import OneFieldAllBounds
/-! TRUE UNCONDITIONAL E2605 rational point Kummer prime selection:
this time retain exactly the projected scalar evaluations 1 and 0
of the selected Gal(Qbar/Q) lift of the genuine finite Galois
arithmetic Frobenius, not just its order six. -/
namespace GPT6HardDescent
open GPT62Morning GPT62GeneralFrob CrossCloseKrull CrossCloseSah groupCohomology
open NumberField GPT62Cyclic CrossCloseCM3 CrossCloseHardParity
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : DecidableEq ℚ := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- True rank-three E2605/Q, canonical rational division points,
genuine 3-Kummer cocycles, a selected rational absolute-Galois
lift, and infinitely many actual distinct rational primes in the
SAME finite number field. The canonical projected seed is 1 and
the test class 0 at the selected lift's square. NONE of the
cohomology, parity, eigenfunctional, or prime-existence hypotheses
are assumed; every one comes from actual E2605. -/
theorem actual_E2605_unconditional_rational_prime_Kummer_SEED_TEST :
  ∃ (P R:RP71) (Q W:AQ71)
    (hQ:3 • Q=actualRationalPoint P)
    (hW:3 • W=actualRationalPoint R),
      let c:=trueCanonical P Q hQ
      let d:=trueCanonical R W hW
      ∃ (l:VQ71→ₗ[ZMod 3] ZMod 3) (g:GQ71) (hg2:g^2∈H71)
        (σ:(K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d)),
        g∉H71 ∧
        (⟨g^2,hg2⟩:H71)∈actionKernel H71 VQ71 ∧
        l (evalFun c (⟨g^2,hg2⟩:H71))=1 ∧
        l (evalFun d (⟨g^2,hg2⟩:H71))=0 ∧
        (∀ x : K71AffineField c d,
          ((σ x : K71AffineField c d) : L71) = g (x : L71)) ∧
        orderOf σ=6 ∧
        ∀ B:ℕ, ∃ (p:ℕ) (I:Ideal (O (K71AffineField c d))),
          p.Prime ∧ B<p ∧ I.IsPrime ∧
          I.under ℤ=Ideal.span {(p:ℤ)} ∧
          (IsArithFrobAt ℤ σ I ∨ IsArithFrobAt ℤ σ⁻¹ I) := by
  obtain ⟨P,R,Q,W,hQ,hW,hclasses,hnonzero⟩ :=
    actual_E2605_two_independent_canonical_H71_classes
  let c:=trueCanonical P Q hQ
  let d:=trueCanonical R W hW
  have hc : LocallyConstantMap H71 VQ71 (evalFun c) :=
    trueCanonical_continuous P Q hQ
  have hd : LocallyConstantMap H71 VQ71 (evalFun d) :=
    trueCanonical_continuous R W hW
  letI : Fact (LocallyConstantMap H71 VQ71 (evalFun c)) := ⟨hc⟩
  letI : Fact (LocallyConstantMap H71 VQ71 (evalFun d)) := ⟨hd⟩
  obtain ⟨l,hl,heig⟩ :=
    fixed_eigenfunctional_of_not_negative complexConj71 conj_order_two
      actual_E2605_complex_conjugation_not_scalar_minus_one
  have hpc : ∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun c (conjElt H71 complexConj71 conj_normalizes_H71 n) =
        (1:ZMod 3) • (complexConj71 • evalFun c n) := by
    intro n hn
    simpa only [one_smul] using trueCanonical_parity P Q hQ n hn
  have hpd : ∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun d (conjElt H71 complexConj71 conj_normalizes_H71 n) =
        (1:ZMod 3) • (complexConj71 • evalFun d n) := by
    intro n hn
    simpa only [one_smul] using trueCanonical_parity R W hW n hn
  obtain ⟨g,hg2,σ,hout,hker,hseed,htest,hrestrict,horder,hprimes⟩ :=
    true_rational_prime_Kummer_seed_and_test c d hclasses hnonzero
      (1:ZMod 3) (by norm_num) hpc hpd l hl
      (fun v => by simpa only [one_mul] using heig v)
  exact ⟨P,R,Q,W,hQ,hW,l,g,hg2,σ,hout,hker,hseed,htest,hrestrict,horder,hprimes⟩

#print axioms actual_E2605_unconditional_rational_prime_Kummer_SEED_TEST
end
end GPT6HardDescent
