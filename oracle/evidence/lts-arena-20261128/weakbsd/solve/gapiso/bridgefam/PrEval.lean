import Mathlib
/-! PrEval: which kernel form of the CM coefficient hc(n) is cheap? one evaluation each at n = 1105. -/
set_option maxRecDepth 400000
namespace PE
noncomputable section

def hcF (n m : ℕ) : ℤ :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

/-- same box, indexed by Finset.range on ℕ. -/
def hcR (n m : ℕ) : ℤ :=
  ((Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1)).filter (fun ij =>
      ((ij.1 : ℤ) - m) ^ 2 + ((ij.2 : ℤ) - m) ^ 2 = (n : ℤ) ∧ ((ij.1 : ℤ) - m) % 2 = 1 ∧
        ((ij.2 : ℤ) - m) % 2 = 0 ∧ (((ij.1 : ℤ) - m) + ((ij.2 : ℤ) - m)) % 4 = 1)).sum (fun ij => (ij.1 : ℤ) - m)

/-- plain list recursion, Int arithmetic only. -/
def hcL (n m : ℕ) : ℤ :=
  ((List.range (2 * m + 1)).map (fun i => ((List.range (2 * m + 1)).map (fun j =>
      let a : ℤ := (i : ℤ) - m
      let b : ℤ := (j : ℤ) - m
      if a * a + b * b = (n : ℤ) ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1 then a else 0)).sum)).sum

theorem tF : hcF 1105 33 < 1000 := by decide +kernel
theorem tR : hcR 1105 33 < 1000 := by decide +kernel
theorem tL : hcL 1105 33 < 1000 := by decide +kernel

end
end PE
