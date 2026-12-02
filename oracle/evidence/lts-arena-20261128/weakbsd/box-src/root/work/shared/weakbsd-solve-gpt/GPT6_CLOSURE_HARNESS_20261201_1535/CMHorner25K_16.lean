import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 16.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_16_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      34513747106040192960895344150322809 1 posHornerWeights25K =
     (newCell 16).p.toNat := by decide
theorem panel25k_16_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      47481116444819605185810239149131892 9 negHornerWeights25K =
     (newCell 16).n.toNat := by decide
#print axioms panel25k_16_positive
#print axioms panel25k_16_negative
end GPT6Fast25K
