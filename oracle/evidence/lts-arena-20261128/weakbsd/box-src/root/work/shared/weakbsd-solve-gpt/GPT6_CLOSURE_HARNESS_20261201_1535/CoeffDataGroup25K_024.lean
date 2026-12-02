import CoeffGroup25K_024
import PairListSemantics
/-! Group 024 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_024 : List (ℕ × ℕ) := [(13073,100), (13077,18), (13109,206), (13121,190), (13169,276), (13177,218), (13189,66), (13217,98), (13221,252), (13229,230), (13241,230), (13253,420), (13261,140), (13289,396), (13313,206), (13337,202), (13369,380), (13417,102), (13421,230), (13441,130), (13457,2), (13469,74), (13553,226), (13573,126), (13577,22), (13597,138), (13613,166), (13617,60), (13633,66), (13637,60), (13649,190), (13653,60)]
def negPairData_024 : List (ℕ × ℕ) := [(13061,68), (13093,226), (13117,180), (13141,68), (13181,182), (13213,108), (13249,114), (13273,132), (13297,158), (13309,170), (13329,210), (13357,38), (13381,190), (13397,178), (13401,198), (13429,36), (13437,42), (13477,222), (13481,120), (13513,86), (13537,18), (13549,44), (13621,28)]
theorem posPairData_valid_024 :
  GPT6CoeffTable.positivePairsOf groupPairs_024 = posPairData_024 := by decide
theorem negPairData_valid_024 :
  GPT6CoeffTable.negativePairsOf groupPairs_024 = negPairData_024 := by decide
def allowedRange_024 : List ℕ :=
  ((List.range 600).map (fun n => n+13054)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_024 : groupIndices_024 = allowedRange_024 := by decide
#print axioms posPairData_valid_024
#print axioms negPairData_valid_024
#print axioms allowedRange_exact_024
end GPT6CoeffCertified25K
