import CoeffMasterCore25K
import CMHorner25KData
/-! Independent exact positive Fourier coefficient sparse-data check. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Pure integer data check that EVERY positive entry of the 2411
signed sparse candidate coefficients is exactly the outward-rounded
Horner representation's decoded, original exponent/weight List. -/
theorem complete_positive_list_matches_horner_certificate :
    allPos = GPT6FixedPoint.decodeGaps 1 GPT6Fast25K.posHornerWeights25K := by
  decide +kernel


#print axioms complete_positive_list_matches_horner_certificate
end GPT6CoeffCertified25K
