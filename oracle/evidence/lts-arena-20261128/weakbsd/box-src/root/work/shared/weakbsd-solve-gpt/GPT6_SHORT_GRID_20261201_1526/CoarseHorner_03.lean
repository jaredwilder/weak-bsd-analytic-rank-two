import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 3: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_03_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 99264437136388920294054016774865478 1 posHornerWeights =
      (GPT6Adaptive21.cell 3).p.toNat := by decide
theorem coarse_panel_03_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 99559790168963374325891065892693716 9 negHornerWeights =
      (GPT6Adaptive21.cell 3).n.toNat := by decide
#print axioms coarse_panel_03_positive_integer_exact
#print axioms coarse_panel_03_negative_integer_exact
end GPT6ShortGrid
