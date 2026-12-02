import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 6: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_06_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 97361004815951008633786651294688737 1 posHornerWeights =
      (GPT6Adaptive21.cell 6).p.toNat := by decide
theorem coarse_panel_06_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 98216277907013037615846055109609457 9 negHornerWeights =
      (GPT6Adaptive21.cell 6).n.toNat := by decide
#print axioms coarse_panel_06_positive_integer_exact
#print axioms coarse_panel_06_negative_integer_exact
end GPT6ShortGrid
