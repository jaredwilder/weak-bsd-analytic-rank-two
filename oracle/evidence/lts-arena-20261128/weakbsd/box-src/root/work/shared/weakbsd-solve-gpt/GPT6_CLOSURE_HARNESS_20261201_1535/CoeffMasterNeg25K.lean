import CoeffMasterCore25K
import CMHorner25KData
/-! Independent exact negative Fourier coefficient sparse-data check. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Independent check of EVERY negative exponent/magnitude entry. -/
theorem complete_negative_list_matches_horner_certificate :
    allNeg = GPT6FixedPoint.decodeGaps 9 GPT6Fast25K.negHornerWeights25K := by
  decide +kernel


#print axioms complete_negative_list_matches_horner_certificate
end GPT6CoeffCertified25K
