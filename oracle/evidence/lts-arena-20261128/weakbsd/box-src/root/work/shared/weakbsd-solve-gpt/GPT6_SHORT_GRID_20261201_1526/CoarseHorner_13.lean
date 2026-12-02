import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 13: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_13_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 71367320563122233783814488099421063 1 posHornerWeights =
      (GPT6Adaptive21.cell 13).p.toNat := by decide
theorem coarse_panel_13_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 79691006773721428800691644694603092 9 negHornerWeights =
      (GPT6Adaptive21.cell 13).n.toNat := by decide
#print axioms coarse_panel_13_positive_integer_exact
#print axioms coarse_panel_13_negative_integer_exact
end GPT6ShortGrid
