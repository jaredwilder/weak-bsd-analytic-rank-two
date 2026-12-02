import Mathlib
/-! bridgefam / HcFast probe: an O(√n) kernel-evaluable form hcS of the box sum hcF (O(n)). -/
set_option maxRecDepth 400000

namespace HcProbe1000

def hcF (n m : ℕ) : ℤ :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

theorem sq_box (a : ℤ) (m n : ℕ) (hn : n < (m + 1) ^ 2) (h : a ^ 2 ≤ (n : ℤ)) : -(m : ℤ) ≤ a ∧ a ≤ m := by
  have hn' : (n : ℤ) < ((m : ℤ) + 1) ^ 2 := by exact_mod_cast hn
  constructor
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ -a - (m + 1) := by linarith
    have h2 : 0 ≤ -a + (m + 1) := by linarith
    nlinarith [mul_nonneg h1 h2]
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ a - (m + 1) := by linarith
    have h2 : 0 ≤ a + (m + 1) := by linarith
    nlinarith [mul_nonneg h1 h2]

/-- the two candidate b's for a given a. -/
def cand (n : ℕ) (a : ℤ) : Finset ℤ := {Int.sqrt ((n : ℤ) - a ^ 2), -Int.sqrt ((n : ℤ) - a ^ 2)}

def hcS (n m : ℕ) : ℤ :=
  (Finset.Icc (-(m : ℤ)) m).sum (fun a => ((cand n a).filter (fun b =>
      a ^ 2 + b ^ 2 = (n : ℤ) ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1)).sum (fun _ => a))

theorem filt_eq (n : ℕ) (a : ℤ) :
    (Finset.Icc (-((Nat.sqrt n : ℕ) : ℤ)) (Nat.sqrt n)).filter (fun b =>
      a ^ 2 + b ^ 2 = (n : ℤ) ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1) =
    (cand n a).filter (fun b => a ^ 2 + b ^ 2 = (n : ℤ) ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1) := by
  ext b
  simp only [cand, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨?_, h⟩
    have hb : (n : ℤ) - a ^ 2 = b * b := by linear_combination h.1.symm
    rw [hb, Int.sqrt_eq]
    rcases Int.natAbs_eq b with e | e
    · exact Or.inl e
    · exact Or.inr e
  · rintro ⟨-, h⟩
    refine ⟨?_, h⟩
    exact sq_box b (Nat.sqrt n) n (Nat.lt_succ_sqrt' n) (by nlinarith [sq_nonneg a, h.1])

theorem hcF_eq_hcS (n : ℕ) : hcF n (Nat.sqrt n) = hcS n (Nat.sqrt n) := by
  unfold hcF hcS
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← filt_eq n a, Finset.sum_filter]

theorem probe : ∀ m < 1000, (m = 9 ∨ m = 13) ∨ -10000 ≤ hcS m (Nat.sqrt m) := by
  decide +kernel

end HcProbe1000

#print axioms HcProbe1000.hcF_eq_hcS
#print axioms HcProbe1000.probe
