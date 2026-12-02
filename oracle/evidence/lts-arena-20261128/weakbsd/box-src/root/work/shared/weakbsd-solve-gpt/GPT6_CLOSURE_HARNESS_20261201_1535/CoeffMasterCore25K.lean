import CoeffGroupsAgg_00
import CoeffGroupsAgg_01
import CoeffGroupsAgg_02
import CoeffGroupsAgg_03
import PairListSemantics
import CMHorner25KData
/-!
PRODUCTION kernel all-coefficients release: 4991 separately checked
actual E2605 L-function values are hierarchically assembled into ONE
literal integer List of signed Fourier coefficients and two exact
positive/negative exponent-magnitude tables. Every group proof imports
its own independent kernel validation of 5 input arithmetic shards.
No external CSV values are accepted without a Lean theorem.
-/
namespace GPT6CoeffCertified25K
open GPT6CoeffTable
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def allIndices : List ℕ :=
  aggIndices_00 ++ aggIndices_01 ++ aggIndices_02 ++ aggIndices_03

def allExpectedPairs : List (ℕ × ℤ) :=
  aggPairs_00 ++ aggPairs_01 ++ aggPairs_02 ++ aggPairs_03

def allPos : List (ℕ × ℕ) :=
  aggPos_00 ++ aggPos_01 ++ aggPos_02 ++ aggPos_03

def allNeg : List (ℕ × ℕ) :=
  aggNeg_00 ++ aggNeg_01 ++ aggNeg_02 ++ aggNeg_03

/-- Main 4991-value true CM coefficient check, composed from 44
proof modules, without evaluating the one-dimensional lattice again. -/
theorem all_4991_executable_CM_coefficients_verified :
    allIndices.map (fun n =>
      (n,GPT6FastE2605.fastE2605Coeff1D n)) = allExpectedPairs := by
  simp only [allIndices,allExpectedPairs,List.map_append,
    aggMapExact_00,aggMapExact_01,aggMapExact_02,aggMapExact_03]

/-- Entire resulting positive sparse coefficient List is formally
proven equal to the concatenated independent expected data lists. -/
theorem all_positive_pairs_from_verified_coefficients :
    positivePairsOf allExpectedPairs = allPos := by
  simp only [allExpectedPairs,allPos,positivePairs_append,
    aggPosExact_00,aggPosExact_01,aggPosExact_02,aggPosExact_03]

/-- Same complete signed statement for the negative coefficient List. -/
theorem all_negative_pairs_from_verified_coefficients :
    negativePairsOf allExpectedPairs = allNeg := by
  simp only [allExpectedPairs,allNeg,negativePairs_append,
    aggNegExact_00,aggNegExact_01,aggNegExact_02,aggNegExact_03]


#print axioms all_4991_executable_CM_coefficients_verified
#print axioms all_positive_pairs_from_verified_coefficients
#print axioms all_negative_pairs_from_verified_coefficients
end GPT6CoeffCertified25K
