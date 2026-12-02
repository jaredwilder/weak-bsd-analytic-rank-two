import Mathlib
set_option maxRecDepth 400000
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 0
namespace PB
noncomputable section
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

def chiT137 : List ℤ := [0, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1]
def chi137 (m : ℕ) : ℤ := chiT137.getD (m % 137) 0
def cF137 (m : ℕ) : ℤ := chi137 m * hcF m (Nat.sqrt m)


theorem cn1370 : ∀ m < 1100, (m = 9 ∨ m = 13 ∨ m = 25 ∨ m = 37 ∨ m = 41 ∨ m = 45 ∨ m = 49 ∨ m = 53 ∨ m = 61 ∨ m = 65 ∨ m = 73 ∨ m = 89 ∨ m = 97 ∨ m = 101 ∨ m = 121 ∨ m = 125 ∨ m = 149 ∨ m = 153 ∨ m = 157 ∨ m = 173 ∨ m = 181 ∨ m = 185 ∨ m = 193 ∨ m = 197 ∨ m = 205 ∨ m = 221 ∨ m = 229 ∨ m = 233 ∨ m = 245 ∨ m = 261 ∨ m = 265 ∨ m = 289 ∨ m = 293 ∨ m = 305 ∨ m = 317 ∨ m = 353 ∨ m = 361 ∨ m = 365 ∨ m = 377 ∨ m = 389 ∨ m = 401 ∨ m = 409 ∨ m = 421 ∨ m = 425 ∨ m = 445 ∨ m = 449 ∨ m = 457 ∨ m = 485 ∨ m = 505 ∨ m = 509 ∨ m = 529 ∨ m = 541 ∨ m = 569 ∨ m = 577 ∨ m = 601 ∨ m = 605 ∨ m = 613 ∨ m = 617 ∨ m = 625 ∨ m = 629 ∨ m = 653 ∨ m = 677 ∨ m = 697 ∨ m = 701 ∨ m = 709 ∨ m = 725 ∨ m = 729 ∨ m = 733 ∨ m = 745 ∨ m = 757 ∨ m = 761 ∨ m = 765 ∨ m = 769 ∨ m = 773 ∨ m = 785 ∨ m = 809 ∨ m = 821 ∨ m = 833 ∨ m = 853 ∨ m = 857 ∨ m = 865 ∨ m = 901 ∨ m = 905 ∨ m = 929 ∨ m = 937 ∨ m = 941 ∨ m = 953 ∨ m = 961 ∨ m = 965 ∨ m = 977 ∨ m = 981 ∨ m = 985 ∨ m = 1009 ∨ m = 1013 ∨ m = 1017 ∨ m = 1021 ∨ m = 1033 ∨ m = 1037 ∨ m = 1049 ∨ m = 1053 ∨ m = 1061 ∨ m = 1073) ∨ 0 ≤ cF137 m := by
  decide +kernel

end
end PB
