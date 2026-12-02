import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 15: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_15_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 47481108150406943686307729371379368 1 posHornerWeights =
      (GPT6Adaptive21.cell 15).p.toNat := by decide
theorem coarse_panel_15_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 60577012848756155237910277273387684 9 negHornerWeights =
      (GPT6Adaptive21.cell 15).n.toNat := by decide
#print axioms coarse_panel_15_positive_integer_exact
#print axioms coarse_panel_15_negative_integer_exact
end GPT6ShortGrid
