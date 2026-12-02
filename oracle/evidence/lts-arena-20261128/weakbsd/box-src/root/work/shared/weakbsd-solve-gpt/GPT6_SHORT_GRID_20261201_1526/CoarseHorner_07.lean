import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 7: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_07_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 96178767464254116049842348863151011 1 posHornerWeights =
      (GPT6Adaptive21.cell 7).p.toNat := by decide
theorem coarse_panel_07_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 97361005426641203352778082814524454 9 negHornerWeights =
      (GPT6Adaptive21.cell 7).n.toNat := by decide
#print axioms coarse_panel_07_positive_integer_exact
#print axioms coarse_panel_07_negative_integer_exact
end GPT6ShortGrid
