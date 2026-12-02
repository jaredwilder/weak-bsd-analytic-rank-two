import FiniteCoefficientPolynomial
import Mathlib
/-!
PRODUCTION finite-sum semantic closure for the coefficient-list table.
A kernel-verified, exact LIST equality of signed coefficients now
suffices to prove a real-polynomial equality at EVERY real q. All
transcendental quantities are symbolic in this lemma.
-/
namespace GPT6CoeffTable
open Finset GPT6SignedBridge GPT6FixedPoint
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Genuine generic positive coefficient list and the finite signed
Euler polynomial are EXACTLY equal at every real q. -/
theorem eval_positive_for_finset (g : ℕ → ℤ) (S : Finset ℕ)
    (q : ℝ) :
    evaluateTerms (positiveTermsOf g S.toList) q =
      ∑ n ∈ S, GPT6SignedBridge.posPart g n * q^n := by
  rw [eval_positiveTermsOf]
  have h := List.sum_toFinset
    (fun n : ℕ => GPT6SignedBridge.posPart g n * q^n)
    (Finset.nodup_toList S)
  rw [Finset.toList_toFinset] at h
  exact h.symm

/-- Genuine generic negative coefficient list evaluation is the finite
negative-magnitude polynomial, without any real arithmetic assumptions. -/
theorem eval_negative_for_finset (g : ℕ → ℤ) (S : Finset ℕ)
    (q : ℝ) :
    evaluateTerms (negativeTermsOf g S.toList) q =
      ∑ n ∈ S, GPT6SignedBridge.negPart g n * q^n := by
  rw [eval_negativeTermsOf]
  have h := List.sum_toFinset
    (fun n : ℕ => GPT6SignedBridge.negPart g n * q^n)
    (Finset.nodup_toList S)
  rw [Finset.toList_toFinset] at h
  exact h.symm

/-- One coefficient-for-coefficient checked equality over a finite list
induces exact equality of the compressed positive lists. -/
theorem positiveTermsOf_congr
    (g h : ℕ → ℤ) (L : List ℕ)
    (hEq : ∀ n ∈ L, g n = h n) :
    positiveTermsOf g L = positiveTermsOf h L := by
  unfold positiveTermsOf
  apply List.filterMap_congr
  intro n hn
  rw [hEq n hn]

/-- Same for the negative list; no sign loss. -/
theorem negativeTermsOf_congr
    (g h : ℕ → ℤ) (L : List ℕ)
    (hEq : ∀ n ∈ L, g n = h n) :
    negativeTermsOf g L = negativeTermsOf h L := by
  unfold negativeTermsOf
  apply List.filterMap_congr
  intro n hn
  rw [hEq n hn]

/-- If the finite signed coefficient lists are EXACTLY the two
supplied lists, the two real-polynomial equalities follow for ALL real
q, without any `native_decide` or numerical reflection at runtime. -/
theorem exact_real_polynomials_of_two_list_identities
    (g : ℕ → ℤ) (S : Finset ℕ)
    (pws nws : List (ℕ × ℕ)) (pmin nmin : ℕ)
    (hPos : positiveTermsOf g S.toList = decodeGaps pmin pws)
    (hNeg : negativeTermsOf g S.toList = decodeGaps nmin nws) :
    ∀ q : ℝ,
      (∑ n ∈ S, GPT6SignedBridge.posPart g n * q^n) =
        evaluateTerms (decodeGaps pmin pws) q ∧
      (∑ n ∈ S, GPT6SignedBridge.negPart g n * q^n) =
        evaluateTerms (decodeGaps nmin nws) q := by
  intro q
  constructor
  · calc
      (∑ n ∈ S, GPT6SignedBridge.posPart g n * q^n) =
        evaluateTerms (positiveTermsOf g S.toList) q :=
          (eval_positive_for_finset g S q).symm
      _ = _ := by rw [hPos]
  · calc
      (∑ n ∈ S, GPT6SignedBridge.negPart g n * q^n) =
        evaluateTerms (negativeTermsOf g S.toList) q :=
          (eval_negative_for_finset g S q).symm
      _ = _ := by rw [hNeg]

#print axioms eval_positive_for_finset
#print axioms eval_negative_for_finset
#print axioms positiveTermsOf_congr
#print axioms exact_real_polynomials_of_two_list_identities
end GPT6CoeffTable
