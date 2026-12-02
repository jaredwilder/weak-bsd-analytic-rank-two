import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 1: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_01_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 99756732796057614450753277909527284 1 posHornerWeights =
      (GPT6Adaptive21.cell 1).p.toNat := by decide
theorem coarse_panel_01_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 99880670776826740273362813121982866 9 negHornerWeights =
      (GPT6Adaptive21.cell 1).n.toNat := by decide
#print axioms coarse_panel_01_positive_integer_exact
#print axioms coarse_panel_01_negative_integer_exact
end GPT6ShortGrid
