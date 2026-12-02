import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 0: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_00_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 99880670748856874521497234295391326 1 posHornerWeights =
      (GPT6Adaptive21.cell 0).p.toNat := by decide
theorem coarse_panel_00_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 99957371058716215658864876725519763 9 negHornerWeights =
      (GPT6Adaptive21.cell 0).n.toNat := by decide
#print axioms coarse_panel_00_positive_integer_exact
#print axioms coarse_panel_00_negative_integer_exact
end GPT6ShortGrid
