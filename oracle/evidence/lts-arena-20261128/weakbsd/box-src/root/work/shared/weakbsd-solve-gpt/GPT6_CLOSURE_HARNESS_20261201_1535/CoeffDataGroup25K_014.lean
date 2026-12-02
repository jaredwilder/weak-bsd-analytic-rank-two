import CoeffGroup25K_014
import PairListSemantics
/-! Group 014 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_014 : List (ℕ × ℕ) := [(7069,150), (7081,108), (7093,260), (7109,94), (7121,110), (7129,54), (7137,180), (7157,60), (7173,66), (7177,22), (7193,134), (7237,162), (7241,228), (7253,46), (7261,308), (7289,4), (7301,98), (7333,126), (7373,12), (7393,94), (7397,156), (7417,38), (7433,106), (7457,82), (7461,162), (7477,18), (7497,42), (7517,22), (7529,154), (7577,118), (7621,30)]
def negPairData_014 : List (ℕ × ℕ) := [(7057,2), (7141,28), (7209,90), (7213,166), (7229,170), (7281,30), (7297,78), (7309,70), (7321,122), (7349,50), (7361,68), (7369,170), (7381,110), (7389,150), (7421,180), (7453,20), (7481,170), (7489,66), (7501,12), (7537,158), (7541,142), (7549,170), (7561,150), (7569,213), (7573,174), (7589,130), (7633,28)]
theorem posPairData_valid_014 :
  GPT6CoeffTable.positivePairsOf groupPairs_014 = posPairData_014 := by decide
theorem negPairData_valid_014 :
  GPT6CoeffTable.negativePairsOf groupPairs_014 = negPairData_014 := by decide
def allowedRange_014 : List ℕ :=
  ((List.range 600).map (fun n => n+7042)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_014 : groupIndices_014 = allowedRange_014 := by decide
#print axioms posPairData_valid_014
#print axioms negPairData_valid_014
#print axioms allowedRange_exact_014
end GPT6CoeffCertified25K
