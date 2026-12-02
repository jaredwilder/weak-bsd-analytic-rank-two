import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 10.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_10_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      89468169474381151412141425480640538 1 posHornerWeights25K =
     (newCell 10).p.toNat := by decide
theorem panel25k_10_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      92359909172210934016558664614152911 9 negHornerWeights25K =
     (newCell 10).n.toNat := by decide
#print axioms panel25k_10_positive
#print axioms panel25k_10_negative
end GPT6Fast25K
