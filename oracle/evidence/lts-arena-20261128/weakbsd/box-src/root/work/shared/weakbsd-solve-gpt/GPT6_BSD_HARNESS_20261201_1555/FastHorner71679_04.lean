import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 04, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_04_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 98842555032196903895992220890824817 1 fastPosHornerWeights =
      (shortCell 4).p.toNat := by decide
theorem fast_panel_04_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 99264437308266178990596418435982376 9 fastNegHornerWeights =
      (shortCell 4).n.toNat := by decide
#print axioms fast_panel_04_positive_integer_exact
#print axioms fast_panel_04_negative_integer_exact
end GPT6FastHarness
