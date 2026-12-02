import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 01, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_01_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 99756732796057614450753277909527284 1 fastPosHornerWeights =
      (shortCell 1).p.toNat := by decide
theorem fast_panel_01_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 99880670776826740273362813121982866 9 fastNegHornerWeights =
      (shortCell 1).n.toNat := by decide
#print axioms fast_panel_01_positive_integer_exact
#print axioms fast_panel_01_negative_integer_exact
end GPT6FastHarness
