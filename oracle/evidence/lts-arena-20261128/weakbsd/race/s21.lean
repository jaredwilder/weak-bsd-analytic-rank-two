import FormalConjectures.Millennium.BSD
/-! /solve step 15 (/jspace): the Jacobsthal sum of y² = x³ - x factors as Σ χ(x)·χ(x²-1) (Jacobi-sum shape),
plus the -Jacobsthal = Hecke match extended to every p ≡ 1 mod 4 below 100. -/
open Finset

theorem jacobsthal_factor (p : ℕ) [Fact p.Prime] :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)
      = ∑ x : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) (x ^ 2 - 1) := by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← map_mul]; congr 1; ring

#check @jacobiSum_mul_jacobiSum_inv
#check @jacobiSum_comm

def jac (p : ℕ) : ℤ :=
  ∑ x ∈ Finset.range p, (if (x ^ 3 + p * p - x) % p = 0 then 0
    else if ∃ y ∈ Finset.range p, (y * y) % p = (x ^ 3 + p * p - x) % p then 1 else -1)

def heckeC (p : ℕ) : ℤ :=
  ((Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (p : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum
    (fun ab => ab.1)

set_option maxRecDepth 200000 in
theorem jacobsthal_eq_hecke_below_100 :
    -jac 53 = heckeC 53 ∧ -jac 61 = heckeC 61 ∧ -jac 73 = heckeC 73 ∧
    -jac 89 = heckeC 89 ∧ -jac 97 = heckeC 97 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
