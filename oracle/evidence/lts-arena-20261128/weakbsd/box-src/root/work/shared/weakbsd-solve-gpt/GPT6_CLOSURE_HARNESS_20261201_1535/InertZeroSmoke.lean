import CMInertZero
/-! True original elliptic E2605 arithmetic zero at high Fourier index. -/
namespace GPT6CoeffAudit
set_option maxHeartbeats 10000000

theorem actual_E2605_zero_21629 :
  (FearlessSquarefreeAnalytic.W 2605).LFunction 21629 = 0 := by
  exact GPT6CMInert.true_E2605_LFunction_zero_of_inert_odd_valuation
    21629 43 (by decide) (by decide) (by decide) (by decide)

#print axioms actual_E2605_zero_21629
end GPT6CoeffAudit
