import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 7.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_07_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      96178767464254116049842348863151011 1 posHornerWeights25K =
     (newCell 7).p.toNat := by decide
theorem panel25k_07_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      97361005426641203352778082814524454 9 negHornerWeights25K =
     (newCell 7).n.toNat := by decide
#print axioms panel25k_07_positive
#print axioms panel25k_07_negative
end GPT6Fast25K
