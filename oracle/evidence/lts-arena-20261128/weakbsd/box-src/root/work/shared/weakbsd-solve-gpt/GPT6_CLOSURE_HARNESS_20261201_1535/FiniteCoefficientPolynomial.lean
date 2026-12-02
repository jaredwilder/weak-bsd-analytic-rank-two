import Exact25kCMTableGate
import E2605FastOneDimAllCoefficients
import Mathlib
/-!
PRODUCTION GENERIC FORMAL POLYNOMIAL TABLE CHECKER.
For ANY integer coefficient g(n) and ANY finite ordered exponent list,
construct the positive/negative sparse decoded-weight lists and prove
that their real exponential-power evaluation equals the corresponding
finite sums of signed integer coefficients. This gives a trusted Lean
transformation from a FINITE executable integer table identity into the
one remaining BSD coefficient-polynomial equality.
No external numerical data, no native_decide, no new axioms.
-/
namespace GPT6CoeffTable
open Finset GPT6SignedBridge GPT6FixedPoint GPT6CM
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def positiveTermsOf (g : ℕ → ℤ) (L : List ℕ) : List (ℕ × ℕ) :=
  L.filterMap (fun n => if 0 < g n then some (n, (g n).toNat) else none)

def negativeTermsOf (g : ℕ → ℤ) (L : List ℕ) : List (ℕ × ℕ) :=
  L.filterMap (fun n => if g n < 0 then some (n, (-g n).toNat) else none)

/-- The nonzero positive sparse list has EXACTLY the same real polynomial
as the original positive part of the integer coefficient function. -/
theorem eval_positiveTermsOf (g : ℕ → ℤ) (L : List ℕ) (q : ℝ) :
    evaluateTerms (positiveTermsOf g L) q =
      (L.map (fun n => GPT6SignedBridge.posPart g n * q^n)).sum := by
  induction L with
  | nil => simp [evaluateTerms, positiveTermsOf]
  | cons n rest ih =>
    by_cases h : 0 < g n
    · have hNonneg : 0 ≤ g n := le_of_lt h
      have hCast : (((g n).toNat:ℕ):ℝ) = (g n:ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hNonneg)
      simp only [positiveTermsOf,List.filterMap_cons,if_pos h,
        List.map_cons,List.sum_cons,evaluateTerms,List.map_cons,
        List.sum_cons]
      change (((g n).toNat:ℕ):ℝ)*q^n +
          evaluateTerms (positiveTermsOf g rest) q =
          GPT6SignedBridge.posPart g n*q^n +
          (rest.map (fun n => GPT6SignedBridge.posPart g n*q^n)).sum
      rw [hCast, ih]
      simp [GPT6SignedBridge.posPart, hNonneg]
    · have hNonpos : g n ≤ 0 := le_of_not_gt h
      simp only [positiveTermsOf,List.filterMap_cons,if_neg h,
        List.map_cons,List.sum_cons]
      change evaluateTerms (positiveTermsOf g rest) q =
          GPT6SignedBridge.posPart g n*q^n +
          (rest.map (fun n => GPT6SignedBridge.posPart g n*q^n)).sum
      rw [ih]
      by_cases he : g n = 0
      · simp [GPT6SignedBridge.posPart, he]
      · have hh : ¬ 0 ≤ g n := by omega
        simp [GPT6SignedBridge.posPart, hh]

/-- The negative sparse list has the identical polynomial to the
negative magnitude part of g(n). -/
theorem eval_negativeTermsOf (g : ℕ → ℤ) (L : List ℕ) (q : ℝ) :
    evaluateTerms (negativeTermsOf g L) q =
      (L.map (fun n => GPT6SignedBridge.negPart g n * q^n)).sum := by
  induction L with
  | nil => simp [evaluateTerms, negativeTermsOf]
  | cons n rest ih =>
    by_cases h : g n < 0
    · have hneg : 0 ≤ -g n := by omega
      have hCast : (((-g n).toNat:ℕ):ℝ) = (-g n:ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hneg)
      simp only [negativeTermsOf,List.filterMap_cons,if_pos h,
        List.map_cons,List.sum_cons,evaluateTerms]
      change (((-g n).toNat:ℕ):ℝ)*q^n +
          evaluateTerms (negativeTermsOf g rest) q =
          GPT6SignedBridge.negPart g n*q^n +
          (rest.map (fun n => GPT6SignedBridge.negPart g n*q^n)).sum
      rw [hCast,ih]
      simp [GPT6SignedBridge.negPart, show ¬0≤g n by omega]
    · have hNonneg : 0 ≤ g n := by omega
      simp only [negativeTermsOf,List.filterMap_cons,if_neg h,
        List.map_cons,List.sum_cons]
      change evaluateTerms (negativeTermsOf g rest) q =
          GPT6SignedBridge.negPart g n*q^n +
          (rest.map (fun n => GPT6SignedBridge.negPart g n*q^n)).sum
      rw [ih]
      simp [GPT6SignedBridge.negPart,hNonneg]

#print axioms eval_positiveTermsOf
#print axioms eval_negativeTermsOf
end GPT6CoeffTable
