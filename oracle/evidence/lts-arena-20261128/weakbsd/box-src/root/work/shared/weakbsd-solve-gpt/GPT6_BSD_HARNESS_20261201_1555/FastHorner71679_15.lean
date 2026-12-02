import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 15, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_15_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 47481108150406943686307729371379368 1 fastPosHornerWeights =
      (shortCell 15).p.toNat := by decide
theorem fast_panel_15_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 60577012848756155237910277273387684 9 fastNegHornerWeights =
      (shortCell 15).n.toNat := by decide
#print axioms fast_panel_15_positive_integer_exact
#print axioms fast_panel_15_negative_integer_exact
end GPT6FastHarness
