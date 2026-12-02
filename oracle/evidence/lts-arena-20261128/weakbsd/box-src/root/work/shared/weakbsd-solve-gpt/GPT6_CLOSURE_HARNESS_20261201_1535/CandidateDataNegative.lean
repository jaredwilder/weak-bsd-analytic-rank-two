import CandidateDataPure
/-! Independent pure integer DATA check that every supplied negative
candidate entry matches the exact prefix-25000 sparse Horner exponent
and negative coefficient gap encoding. No actual LFunction theorem. -/
namespace GPT6CoeffTableData25K
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem all_negative_sparse_data_exact :
    negativePairsOf candidatePairs =
    GPT6FixedPoint.decodeGaps 9 GPT6Fast25K.negHornerWeights25K := by decide +kernel


#print axioms all_negative_sparse_data_exact
end GPT6CoeffTableData25K
