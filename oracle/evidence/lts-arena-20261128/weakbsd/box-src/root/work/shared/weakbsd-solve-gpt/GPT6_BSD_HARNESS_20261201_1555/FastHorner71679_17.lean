import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 17, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_17_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 23214651932190412706687245504534216 1 fastPosHornerWeights =
      (shortCell 17).p.toNat := by decide
theorem fast_panel_17_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 34513755717167555434146515479724836 9 fastNegHornerWeights =
      (shortCell 17).n.toNat := by decide
#print axioms fast_panel_17_positive_integer_exact
#print axioms fast_panel_17_negative_integer_exact
end GPT6FastHarness
