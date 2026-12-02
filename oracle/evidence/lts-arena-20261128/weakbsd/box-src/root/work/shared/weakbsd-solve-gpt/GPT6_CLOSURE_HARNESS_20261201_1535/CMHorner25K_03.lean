import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 3.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_03_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      99264437136388920294054016774865478 1 posHornerWeights25K =
     (newCell 3).p.toNat := by decide
theorem panel25k_03_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      99559790168963374325891065892693716 9 negHornerWeights25K =
     (newCell 3).n.toNat := by decide
#print axioms panel25k_03_positive
#print axioms panel25k_03_negative
end GPT6Fast25K
