import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 2.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_02_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      99559790065947479260020634006497759 1 posHornerWeights25K =
     (newCell 2).p.toNat := by decide
theorem panel25k_02_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      99756732853042191865361547563358227 9 negHornerWeights25K =
     (newCell 2).n.toNat := by decide
#print axioms panel25k_02_positive
#print axioms panel25k_02_negative
end GPT6Fast25K
