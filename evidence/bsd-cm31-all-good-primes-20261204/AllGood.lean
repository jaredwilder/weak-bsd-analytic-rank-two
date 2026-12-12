import Coverage
/-! All rational primes outside the exact five-element exceptional set:
the actual native Euler-product fibres and their norm exponents. -/
namespace BSDLift
open WeierstrassCurve IsDedekindDomain Polynomial
open GPT6CM31TrueMaximalOrderBridge
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩

def ratProduct (p:ℕ) (hp:p.Prime) : Polynomial ℤ :=
  let v:=ratPlace p hp
  ((FearlessSquarefreeAnalytic.W 2605).baseChange (BSDLift.Fv v)).localPolynomial (BSDLift.Rv v) *
  ((FearlessSquarefreeAnalytic.W 80755).baseChange (BSDLift.Fv v)).localPolynomial (BSDLift.Rv v)

def kPoly (v:HeightOneSpectrum OK) : Polynomial ℤ :=
  (E2605_K31_GLOBAL.baseChange (BSDLift.Fv v)).localPolynomial (BSDLift.Rv v)

theorem all_good_native (p:ℕ) (hp:p.Prime)
    (h2:p≠2) (h3:p≠3) (h5:p≠5) (h31:p≠31) (h521:p≠521) :
    (∃ V:HeightOneSpectrum OK,
       (∀ v:HeightOneSpectrum OK,(p:OK)∈v.asIdeal ↔ v=V) ∧
       Ideal.absNorm V.asIdeal=p*p ∧ (kPoly V).comp (X^2)=ratProduct p hp) ∨
    (∃ V1 V2:HeightOneSpectrum OK,V1≠V2 ∧
       (∀ v:HeightOneSpectrum OK,(p:OK)∈v.asIdeal ↔ v=V1 ∨ v=V2) ∧
       Ideal.absNorm V1.asIdeal=p ∧ Ideal.absNorm V2.asIdeal=p ∧
       kPoly V1*kPoly V2=ratProduct p hp) := by
  obtain ⟨hlarge,hgood,hi|⟨d,hd,hd0,htwo⟩⟩:=good_prime_cover p hp h2 h3 h5 h31 h521
  · left
    let V:=inertPlace p hp hi
    refine ⟨V,?_,?_,inert_product_native p hp hi hlarge hgood⟩
    · intro v
      constructor
      · exact inert_unique p hp hi v
      · rintro rfl
        exact Ideal.mem_span_singleton_self _
    · change Ideal.absNorm (IK p)=p*p
      change Nat.card (OK ⧸ IK p)=p*p
      exact true_CM31_actual_ringOfIntegers_residue_card p
  · right
    let V1:=splitPlace p hp d hd htwo hd0 true
    let V2:=splitPlace p hp d hd htwo hd0 false
    refine ⟨V1,V2,splitPlace_distinct p hp d hd htwo hd0,?_,?_,?_,split_product_native p hp d hd htwo hd0 hlarge hgood⟩
    · intro v
      constructor
      · exact splitPlace_exhaustive p hp d hd htwo hd0 v
      · rintro (rfl|rfl)
        all_goals
          change (p:OK)∈RingHom.ker (splitEval p hp d hd htwo hd0 _)
          rw [RingHom.mem_ker,map_natCast]; simp
    · change Nat.card (OK ⧸ RingHom.ker (splitEval p hp d hd htwo hd0 true))=p
      exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective (splitEval_surj p hp d hd htwo hd0 true)).toEquiv).trans (Nat.card_zmod p)
    · change Nat.card (OK ⧸ RingHom.ker (splitEval p hp d hd htwo hd0 false))=p
      exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective (splitEval_surj p hp d hd htwo hd0 false)).toEquiv).trans (Nat.card_zmod p)
#print axioms all_good_native
end
end BSDLift
