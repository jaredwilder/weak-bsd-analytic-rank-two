import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 13.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_13_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      71367320563122233783814488099421063 1 posHornerWeights25K =
     (newCell 13).p.toNat := by decide
theorem panel25k_13_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      79691006773721428800691644694603092 9 negHornerWeights25K =
     (newCell 13).n.toNat := by decide
#print axioms panel25k_13_positive
#print axioms panel25k_13_negative
end GPT6Fast25K
