import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 14.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_14_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      60577005727294384970217204781314870 1 posHornerWeights25K =
     (newCell 14).p.toNat := by decide
theorem panel25k_14_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      71367326209335690151768076877968497 9 negHornerWeights25K =
     (newCell 14).n.toNat := by decide
#print axioms panel25k_14_positive
#print axioms panel25k_14_negative
end GPT6Fast25K
