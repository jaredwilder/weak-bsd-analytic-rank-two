import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 6.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_06_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      97361004815951008633786651294688737 1 posHornerWeights25K =
     (newCell 6).p.toNat := by decide
theorem panel25k_06_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      98216277907013037615846055109609457 9 negHornerWeights25K =
     (newCell 6).n.toNat := by decide
#print axioms panel25k_06_positive
#print axioms panel25k_06_negative
end GPT6Fast25K
