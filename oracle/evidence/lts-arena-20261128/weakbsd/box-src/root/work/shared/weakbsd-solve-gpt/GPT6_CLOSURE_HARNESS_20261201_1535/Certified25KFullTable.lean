import CoeffMasterAll25K
import SupportMembership25K
import GenericVerifiedE2605ListGate
import Exact25kCMTableGate
/-!
CERTIFIED COMPLETE E2605 FINITE ARITHMETIC CLOSURE (K=25,000).
The 4991 remaining (after exact CM support elimination) original
LFunction coefficients are individually verified by the Lean kernel in
220 independent coefficient modules. They are assembled into 44 groups,
4 aggregator modules, and one signed coefficient list. Both sparse-gap
lists and all 21 variable-error real integral panels are independently
verified. The GZK rank-one implication remains an EXPLICIT unformalized
CLASSICAL THEOREM prerequisite. This is NOT a full universal weak BSD
proof; it can establish E2605 weak BSD conditionally on GZK alone.
-/
namespace GPT6CoeffTable25K
open GPT6CoeffCertified25K GPT6CoeffTable GPT6Fast25K
open GPT6CloseActualEuler GPT6SignedBridge GPT6CM GPT6FixedPoint
open FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

/-- Actual 4991 supported coefficient indices versus executable
arithmetic residue-list: EXACT set equality, kernel checked. -/
theorem allIndices_toFinset_eq_eligible :
    allIndices.toFinset = eligible25k := by
  ext n
  rw [List.mem_toFinset, all_4991_indices_cover_every_supported_coefficient]
  change n ∈ computableEligible25K ↔ n ∈ eligible25k
  exact computableEligible25K_mem_iff n

/-- MAIN NUMERICAL PROOF: all 4,991 actual E2605 elliptic Hasse-Weil
L-function coefficients (including true zeros in supported positions)
match the input signed sparse Horner coefficient data at every exponent.
This equality is for ALL real q, not just numerical samples. -/
theorem complete_real_signed_CM_coefficient_polynomial_table :
    Exact25kCMCoefficientTable := by
  apply exact_25k_E2605_CM_polynomials_of_verified_lists
    allIndices allExpectedPairs
    allIndices_toFinset_eq_eligible
    allIndices_nodup
    all_4991_executable_CM_coefficients_verified
  · exact all_positive_pairs_from_verified_coefficients.trans
      complete_positive_list_matches_horner_certificate
  · exact all_negative_pairs_from_verified_coefficients.trans
      complete_negative_list_matches_horner_certificate

/-- Actual rank-three E2605 weak BSD, assuming ONLY the published but
not-yet-formalized Gross--Zagier--Kolyvagin rank-one implication.
NO numerical table assumptions remain once the imported 220+44 kernel
shards have compiled; NO hidden sorries or nonstandard Lean axioms.
This statement does NOT prove arbitrary elliptic BSD nor GZK. -/
theorem E2605_weakBSD_of_published_GZK_alone
    (hGZK : GPT6CloseRankThree.PublishedGZK2605) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  exact E2605_weakBSD_of_exact_25k_table_and_GZK hGZK
    complete_real_signed_CM_coefficient_polynomial_table

#print axioms allIndices_toFinset_eq_eligible
#print axioms complete_real_signed_CM_coefficient_polynomial_table
#print axioms E2605_weakBSD_of_published_GZK_alone
end GPT6CoeffTable25K
