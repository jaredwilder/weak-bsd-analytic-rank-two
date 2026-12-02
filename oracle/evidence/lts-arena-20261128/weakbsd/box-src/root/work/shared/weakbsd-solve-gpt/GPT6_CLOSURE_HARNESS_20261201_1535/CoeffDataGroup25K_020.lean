import CoeffGroup25K_020
import PairListSemantics
/-! Group 020 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_020 : List (ℕ × ℕ) := [(10709,206), (10737,78), (10753,206), (10769,110), (10777,324), (10781,182), (10809,150), (10817,140), (10829,84), (10837,178), (10841,68), (10853,194), (10877,84), (10937,22), (10953,186), (10973,74), (11009,12), (11041,180), (11061,210), (11089,276), (11093,206), (11113,154), (11117,122), (11133,54), (11141,348), (11161,138), (11169,36), (11173,194), (11177,38), (11213,134), (11221,210), (11237,100)]
def negPairData_020 : List (ℕ × ℕ) := [(10657,162), (10673,300), (10693,26), (10701,300), (10729,54), (10733,166), (10789,190), (10861,90), (10889,134), (10897,100), (10909,106), (10917,162), (10933,426), (10949,130), (10957,198), (10961,252), (10993,114), (11029,260), (11057,178), (11069,170), (11097,198), (11101,52), (11149,186), (11197,182), (11241,90)]
theorem posPairData_valid_020 :
  GPT6CoeffTable.positivePairsOf groupPairs_020 = posPairData_020 := by decide
theorem negPairData_valid_020 :
  GPT6CoeffTable.negativePairsOf groupPairs_020 = negPairData_020 := by decide
def allowedRange_020 : List ℕ :=
  ((List.range 604).map (fun n => n+10650)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_020 : groupIndices_020 = allowedRange_020 := by decide
#print axioms posPairData_valid_020
#print axioms negPairData_valid_020
#print axioms allowedRange_exact_020
end GPT6CoeffCertified25K
