import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 12, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_12_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 79691002530812104864828334711257180 1 fastPosHornerWeights =
      (shortCell 12).p.toNat := by decide
theorem fast_panel_12_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 85304277024355849778641345157434471 9 fastNegHornerWeights =
      (shortCell 12).n.toNat := by decide
#print axioms fast_panel_12_positive_integer_exact
#print axioms fast_panel_12_negative_integer_exact
end GPT6FastHarness
