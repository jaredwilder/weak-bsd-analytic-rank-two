import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 9: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_09_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 92359907450624474372605706524539409 1 posHornerWeights =
      (GPT6Adaptive21.cell 9).p.toNat := by decide
theorem coarse_panel_09_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 94587325756263456760781100295592083 9 negHornerWeights =
      (GPT6Adaptive21.cell 9).n.toNat := by decide
#print axioms coarse_panel_09_positive_integer_exact
#print axioms coarse_panel_09_negative_integer_exact
end GPT6ShortGrid
