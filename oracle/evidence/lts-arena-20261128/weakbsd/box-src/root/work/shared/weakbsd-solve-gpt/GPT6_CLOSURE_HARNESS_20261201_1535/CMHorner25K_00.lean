import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 0.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_00_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      99880670748856874521497234295391326 1 posHornerWeights25K =
     (newCell 0).p.toNat := by decide
theorem panel25k_00_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      99957371058716215658864876725519763 9 negHornerWeights25K =
     (newCell 0).n.toNat := by decide
#print axioms panel25k_00_positive
#print axioms panel25k_00_negative
end GPT6Fast25K
