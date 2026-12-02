import E2605UnconditionalKummerPrimeDetector
import K71EveryArithmeticFrobLiftDetects
/-! True E2605/Q, canonical rational MW 3-Kummer classes, actual
finite Galois number field, infinite rational Frobenius primes.
At EACH such prime, EVERY absolute-Galois lift of the realized
Frobenius automorphism (or its inverse) has nonzero seed and ZERO
test Kummer scalar on its square. The actual choice-of-lift
ambiguity has been eliminated without any new arithmetic premise. -/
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

/-- Main direct Kolyvagin arithmetic prime-selection closure from
actual original E2605 rational Mordell--Weil rank-three data:
ONE genuine finite rational Galois number field, ONE 3-Kummer
seed/test pair, and infinitely many honest rational primes, WITH
KUMMER NONZERO/ZERO TEST FOR ALL ACTUAL GALOIS FROBENIUS LIFTS.
THIS DOES NOT establish a Heegner height/Gross--Zagier Euler-system
Selmer rank bound or the analytic derivative H 1 = 0. -/
theorem actual_E2605_every_rational_Frobenius_lift_has_selected_Kummer_values :
  ∃ (P R:RP71) (Q W:AQ71)
    (hQ:3 • Q=actualRationalPoint P)
    (hW:3 • W=actualRationalPoint R),
      let c:=trueCanonical P Q hQ
      let d:=trueCanonical R W hW
      ∃ (l:VQ71→ₗ[ZMod 3] ZMod 3) (g:GQ71)
        (σ:(K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d)),
        (∀ x:K71AffineField c d,
          ((σ x:K71AffineField c d):L71)=g (x:L71)) ∧
        orderOf σ=6 ∧
        ∀ B:ℕ, ∃ (p:ℕ) (I:Ideal (O (K71AffineField c d))),
          p.Prime ∧ B<p ∧ I.IsPrime ∧
          I.under ℤ=Ideal.span {(p:ℤ)} ∧
          ((IsArithFrobAt ℤ σ I ∨ IsArithFrobAt ℤ σ⁻¹ I) ∧
           (∀ h:GQ71,
             ((∀ x:K71AffineField c d, h (x:L71)=(σ x:L71)) ∨
              (∀ x:K71AffineField c d, h (x:L71)=(σ⁻¹ x:L71))) →
             ∃ hh2:h^2∈H71,
              (⟨h^2,hh2⟩:H71)∈actionKernel H71 VQ71 ∧
              l (evalFun c ⟨h^2,hh2⟩)≠0 ∧
              l (evalFun d ⟨h^2,hh2⟩)=0)) := by
  obtain ⟨P,R,Q,W,hQ,hW,l,g,hg2,σ,hout,hker,hseed,htest,hres,horder,hprimes⟩ :=
    actual_E2605_unconditional_rational_prime_Kummer_SEED_TEST
  let c:=trueCanonical P Q hQ
  let d:=trueCanonical R W hW
  have hcc : LocallyConstantMap H71 VQ71 (evalFun c) :=
    trueCanonical_continuous P Q hQ
  have hdd : LocallyConstantMap H71 VQ71 (evalFun d) :=
    trueCanonical_continuous R W hW
  refine ⟨P,R,Q,W,hQ,hW,l,g,σ,hres,horder,?_⟩
  intro B
  obtain ⟨p,I,hp,hB,hI,hunder,hfrob⟩ := hprimes B
  refine ⟨p,I,hp,hB,hI,hunder,hfrob,?_⟩
  intro h hh
  exact true_K71_all_frobenius_forward_inverse_lifts_detect
    c d hcc hdd l g hg2 hker hseed htest σ hres h hh

#print axioms actual_E2605_every_rational_Frobenius_lift_has_selected_Kummer_values
end
end GPT6HardDescent
