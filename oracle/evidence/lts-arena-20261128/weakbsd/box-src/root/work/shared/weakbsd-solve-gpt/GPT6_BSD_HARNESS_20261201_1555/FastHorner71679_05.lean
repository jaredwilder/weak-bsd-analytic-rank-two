import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 05, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_05_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 98216277492425795368248885623793234 1 fastPosHornerWeights =
      (shortCell 5).p.toNat := by decide
theorem fast_panel_05_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 98842555302078113512833001949679057 9 fastNegHornerWeights =
      (shortCell 5).n.toNat := by decide
#print axioms fast_panel_05_positive_integer_exact
#print axioms fast_panel_05_negative_integer_exact
end GPT6FastHarness
