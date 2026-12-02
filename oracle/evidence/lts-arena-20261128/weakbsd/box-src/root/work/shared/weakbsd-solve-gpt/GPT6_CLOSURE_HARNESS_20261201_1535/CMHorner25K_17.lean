import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 17.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_17_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      23214651932190412706687245504534216 1 posHornerWeights25K =
     (newCell 17).p.toNat := by decide
theorem panel25k_17_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      34513755717167555434146515479724836 9 negHornerWeights25K =
     (newCell 17).n.toNat := by decide
#print axioms panel25k_17_positive
#print axioms panel25k_17_negative
end GPT6Fast25K
