import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 11, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_11_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 85304273844392202196800398319009186 1 fastPosHornerWeights =
      (shortCell 11).p.toNat := by decide
theorem fast_panel_11_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 89468171809542117550496239308927868 9 fastNegHornerWeights =
      (shortCell 11).n.toNat := by decide
#print axioms fast_panel_11_positive_integer_exact
#print axioms fast_panel_11_negative_integer_exact
end GPT6FastHarness
