import CoeffGroup25K_003
import PairListSemantics
/-! Group 003 independent kernel-filtered data receipts, 100
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_003 : List (ℕ × ℕ) := [(1213,54), (1233,66), (1249,30), (1261,108), (1289,70), (1301,50), (1313,12), (1321,10), (1341,42), (1377,18), (1417,36), (1421,70), (1481,70), (1489,66), (1493,14), (1537,140), (1553,46), (1557,78), (1573,66), (1609,6), (1613,26), (1621,78), (1657,38), (1669,30), (1681,59), (1693,74), (1697,82)]
def negPairData_003 : List (ℕ × ℕ) := [(1201,50), (1217,62), (1229,70), (1237,18), (1241,12), (1277,22), (1297,2), (1361,62), (1369,33), (1373,74), (1381,30), (1409,50), (1413,66), (1429,46), (1433,74), (1453,6), (1469,84), (1513,20), (1517,20), (1521,69), (1549,70), (1597,42), (1601,2), (1629,54), (1637,62), (1649,36)]
theorem posPairData_valid_003 :
  GPT6CoeffTable.positivePairsOf groupPairs_003 = posPairData_003 := by decide
theorem negPairData_valid_003 :
  GPT6CoeffTable.negativePairsOf groupPairs_003 = negPairData_003 := by decide
def allowedRange_003 : List ℕ :=
  ((List.range 500).map (fun n => n+1198)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_003 : groupIndices_003 = allowedRange_003 := by decide
#print axioms posPairData_valid_003
#print axioms negPairData_valid_003
#print axioms allowedRange_exact_003
end GPT6CoeffCertified25K
