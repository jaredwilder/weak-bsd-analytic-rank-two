import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 20.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_20_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      2843286707922621325608058142755493 1 posHornerWeights25K =
     (newCell 20).p.toNat := by decide
theorem panel25k_20_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      7476397659633226221340119400202765 9 negHornerWeights25K =
     (newCell 20).n.toNat := by decide
#print axioms panel25k_20_positive
#print axioms panel25k_20_negative
end GPT6Fast25K
