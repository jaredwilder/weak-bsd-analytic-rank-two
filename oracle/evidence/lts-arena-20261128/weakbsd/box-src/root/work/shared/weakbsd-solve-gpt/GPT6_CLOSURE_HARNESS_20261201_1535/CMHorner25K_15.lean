import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 15.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_15_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      47481108150406943686307729371379368 1 posHornerWeights25K =
     (newCell 15).p.toNat := by decide
theorem panel25k_15_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      60577012848756155237910277273387684 9 negHornerWeights25K =
     (newCell 15).n.toNat := by decide
#print axioms panel25k_15_positive
#print axioms panel25k_15_negative
end GPT6Fast25K
