import Exact25kCMTableGate
import Mathlib
/-! Pure mathematical support-of-selected-cutoff index correspondence,
with an executable List representation and the real original E2605
first-25000 coefficient support. No giant numeric data imported. -/
namespace GPT6CoeffTable25K
open GPT6CloseActualEuler GPT6Fast25K GPT6CM
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def computableEligible25K : List ℕ :=
  (List.range 25001).filter
    (fun n => 1 ≤ n ∧ n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)

private theorem selected25000_iff_bounds (n : ℕ) :
    n ∈ GPT6CloseActualEuler.selected 25000 ↔ 1 ≤ n ∧ n ≤ 25000 := by
  change n ∈ (Finset.range 25000).image Nat.succ ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k,hk,hkn⟩
    rw [Finset.mem_range] at hk
    omega
  · rintro ⟨hn1,hn2⟩
    refine ⟨n-1, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega

/-- The arithmetic candidate list has exactly the same members as the
original selected first 25000 elliptic coefficient set after CM support
filter, without depending on the 4991 candidate values. -/
theorem computableEligible25K_mem_iff (n : ℕ) :
    n ∈ computableEligible25K ↔ n ∈ eligible25k := by
  unfold computableEligible25K eligible25k
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  rw [Finset.mem_filter]
  rw [selected25000_iff_bounds]
  change (n < 25001 ∧ 1 ≤ n ∧ n % 4 = 1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n) ↔
    ((1 ≤ n ∧ n ≤ 25000) ∧
      (n % 4 = 1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n))
  omega

/-- The generated candidate List is duplicate-free, so the real finite
sums may be calculated directly from the ordered integer list. -/
theorem computableEligible25K_nodup : computableEligible25K.Nodup := by
  unfold computableEligible25K
  exact List.Nodup.filter _ List.nodup_range

#print axioms computableEligible25K_mem_iff
#print axioms computableEligible25K_nodup
end GPT6CoeffTable25K
