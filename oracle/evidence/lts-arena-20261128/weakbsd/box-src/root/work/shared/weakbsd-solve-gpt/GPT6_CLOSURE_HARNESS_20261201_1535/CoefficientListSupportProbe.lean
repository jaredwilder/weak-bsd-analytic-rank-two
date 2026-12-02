import CoeffGroup25K_000
/-! Pure integer, proof-checkable generator for the candidate support list. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
def allComp001 : List ℕ := (List.range 398).filter (fun n => 1 ≤ n ∧ n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem group_000_exact_indices : groupIndices_000 = allComp001 := by decide +kernel
#print axioms group_000_exact_indices
end GPT6CoeffCertified25K
