import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 5.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_05_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      98216277492425795368248885623793234 1 posHornerWeights25K =
     (newCell 5).p.toNat := by decide
theorem panel25k_05_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      98842555302078113512833001949679057 9 negHornerWeights25K =
     (newCell 5).n.toNat := by decide
#print axioms panel25k_05_positive
#print axioms panel25k_05_negative
end GPT6Fast25K
