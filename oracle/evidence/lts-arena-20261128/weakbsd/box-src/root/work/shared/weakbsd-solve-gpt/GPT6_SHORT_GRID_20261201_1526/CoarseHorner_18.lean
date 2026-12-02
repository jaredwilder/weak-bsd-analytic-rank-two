import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 18: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_18_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 14008750303560857245824882483148221 1 posHornerWeights =
      (GPT6Adaptive21.cell 18).p.toNat := by decide
theorem coarse_panel_18_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 23214659883393477628769840037569650 9 negHornerWeights =
      (GPT6Adaptive21.cell 18).n.toNat := by decide
#print axioms coarse_panel_18_positive_integer_exact
#print axioms coarse_panel_18_negative_integer_exact
end GPT6ShortGrid
