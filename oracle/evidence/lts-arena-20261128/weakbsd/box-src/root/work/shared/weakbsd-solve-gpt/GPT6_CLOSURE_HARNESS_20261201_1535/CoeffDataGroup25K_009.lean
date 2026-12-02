import CoeffGroup25K_009
import PairListSemantics
/-! Group 009 independent kernel-filtered data receipts, 100
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_009 : List (ℕ × ℕ) := [(4201,102), (4217,22), (4229,130), (4261,130), (4289,130), (4321,140), (4329,36), (4357,2), (4361,70), (4369,4), (4373,46), (4421,130), (4437,60), (4441,58), (4457,38), (4469,60), (4481,130), (4513,94), (4549,130), (4573,52), (4589,204), (4621,122), (4649,10), (4657,78), (4673,14), (4693,114)]
def negPairData_009 : List (ℕ × ℕ) := [(4241,130), (4253,106), (4273,114), (4293,126), (4297,122), (4337,98), (4349,86), (4381,108), (4397,122), (4409,106), (4453,60), (4477,22), (4489,67), (4493,134), (4517,98), (4537,60), (4553,220), (4561,62), (4581,30), (4597,82), (4633,140), (4637,118)]
theorem posPairData_valid_009 :
  GPT6CoeffTable.positivePairsOf groupPairs_009 = posPairData_009 := by decide
theorem negPairData_valid_009 :
  GPT6CoeffTable.negativePairsOf groupPairs_009 = negPairData_009 := by decide
def allowedRange_009 : List ℕ :=
  ((List.range 504).map (fun n => n+4198)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_009 : groupIndices_009 = allowedRange_009 := by decide
#print axioms posPairData_valid_009
#print axioms negPairData_valid_009
#print axioms allowedRange_exact_009
end GPT6CoeffCertified25K
