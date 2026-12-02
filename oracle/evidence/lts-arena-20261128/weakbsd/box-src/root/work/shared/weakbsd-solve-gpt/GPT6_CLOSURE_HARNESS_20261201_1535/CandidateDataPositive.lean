import CandidateDataPure
/-! Independent pure integer DATA check that every supplied positive
candidate entry matches the exact prefix-25000 sparse Horner exponent
and positive coefficient gap encoding. No actual LFunction theorem. -/
namespace GPT6CoeffTableData25K
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem all_positive_sparse_data_exact :
    positivePairsOf candidatePairs =
    GPT6FixedPoint.decodeGaps 1 GPT6Fast25K.posHornerWeights25K := by decide +kernel


#print axioms all_positive_sparse_data_exact
end GPT6CoeffTableData25K
