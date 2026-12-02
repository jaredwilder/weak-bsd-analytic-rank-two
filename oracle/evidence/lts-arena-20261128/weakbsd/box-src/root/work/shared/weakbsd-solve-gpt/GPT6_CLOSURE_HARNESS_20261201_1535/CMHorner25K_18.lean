import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 18.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_18_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      14008750303560857245824882483148221 1 posHornerWeights25K =
     (newCell 18).p.toNat := by decide
theorem panel25k_18_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      23214659883393477628769840037569650 9 negHornerWeights25K =
     (newCell 18).n.toNat := by decide
#print axioms panel25k_18_positive
#print axioms panel25k_18_negative
end GPT6Fast25K
