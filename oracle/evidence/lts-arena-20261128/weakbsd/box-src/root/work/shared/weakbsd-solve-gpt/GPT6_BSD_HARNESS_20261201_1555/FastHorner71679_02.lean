import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 02, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_02_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 99559790065947479260020634006497759 1 fastPosHornerWeights =
      (shortCell 2).p.toNat := by decide
theorem fast_panel_02_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 99756732853042191865361547563358227 9 fastNegHornerWeights =
      (shortCell 2).n.toNat := by decide
#print axioms fast_panel_02_positive_integer_exact
#print axioms fast_panel_02_negative_integer_exact
end GPT6FastHarness
