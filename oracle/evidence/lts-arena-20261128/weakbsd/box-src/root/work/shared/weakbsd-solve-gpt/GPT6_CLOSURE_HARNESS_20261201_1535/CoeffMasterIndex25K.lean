import CoeffMasterCore25K
/-! Independent exact candidate index-support check, 4991 entries. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Purely computable residue-support enumeration, intentionally
independent of any noncomputable LFunction or elliptic proof. -/
def expectedAllowedIndexList : List ℕ :=
  (List.range 25001).filter
    (fun n => 1 ≤ n ∧ n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)

/-- Pure integer data checks of ALL 4991 index membership conditions
versus the ORIGINAL finite 25000-term support. -/
theorem all_4991_indices_cover_every_supported_coefficient :
    allIndices = expectedAllowedIndexList := by decide +kernel

/-- The arithmetic-support index List is duplicate-free, so all
finite sums over this List are exact and use every coefficient once. -/
theorem allIndices_nodup : allIndices.Nodup := by
  rw [all_4991_indices_cover_every_supported_coefficient]
  exact List.Nodup.filter _ List.nodup_range


#print axioms all_4991_indices_cover_every_supported_coefficient
#print axioms allIndices_nodup
end GPT6CoeffCertified25K
