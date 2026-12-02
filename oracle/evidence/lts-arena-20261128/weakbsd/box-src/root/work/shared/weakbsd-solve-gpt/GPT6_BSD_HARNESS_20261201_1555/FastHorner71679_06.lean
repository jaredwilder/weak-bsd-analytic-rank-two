import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 06, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_06_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 97361004815951008633786651294688737 1 fastPosHornerWeights =
      (shortCell 6).p.toNat := by decide
theorem fast_panel_06_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 98216277907013037615846055109609457 9 fastNegHornerWeights =
      (shortCell 6).n.toNat := by decide
#print axioms fast_panel_06_positive_integer_exact
#print axioms fast_panel_06_negative_integer_exact
end GPT6FastHarness
