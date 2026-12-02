import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 12.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_12_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      79691002530812104864828334711257180 1 posHornerWeights25K =
     (newCell 12).p.toNat := by decide
theorem panel25k_12_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      85304277024355849778641345157434471 9 negHornerWeights25K =
     (newCell 12).n.toNat := by decide
#print axioms panel25k_12_positive
#print axioms panel25k_12_negative
end GPT6Fast25K
