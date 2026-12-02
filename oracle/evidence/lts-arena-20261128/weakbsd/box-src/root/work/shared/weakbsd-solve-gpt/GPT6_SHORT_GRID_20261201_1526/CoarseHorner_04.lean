import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 4: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_04_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 98842555032196903895992220890824817 1 posHornerWeights =
      (GPT6Adaptive21.cell 4).p.toNat := by decide
theorem coarse_panel_04_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 99264437308266178990596418435982376 9 negHornerWeights =
      (GPT6Adaptive21.cell 4).n.toNat := by decide
#print axioms coarse_panel_04_positive_integer_exact
#print axioms coarse_panel_04_negative_integer_exact
end GPT6ShortGrid
