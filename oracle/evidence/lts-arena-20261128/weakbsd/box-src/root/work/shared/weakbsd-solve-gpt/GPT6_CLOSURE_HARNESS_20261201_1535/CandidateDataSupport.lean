import CandidateDataPure
/-! Independent kernel check that the 4991 proposed nonzero candidates
cover exactly the arithmetic support of the genuine first25000 elliptic
L-function coefficients. This verifies ONLY indices, not values. -/
namespace GPT6CoeffTableData25K
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem all_supported_indices_exact : candidateIndices = expectedIndices := by decide +kernel

theorem candidate_index_nodup : candidateIndices.Nodup := by
  rw [all_supported_indices_exact]
  exact List.Nodup.filter _ List.nodup_range


#print axioms all_supported_indices_exact
#print axioms candidate_index_nodup
end GPT6CoeffTableData25K
