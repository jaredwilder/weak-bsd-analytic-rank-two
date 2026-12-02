import FormalConjectures.Millennium.BSD
/-! /solve step 17 (/jspace) idea 2 check: Jacobsthal's two-square identity (S(1)/2)² + (S(r)/2)² = p
(r a quadratic non-residue) at p = 5, 13, 17, 29, 37, 41. -/

/-- computable Jacobsthal sum Σ_x χ(x³ - t x) over ZMod p via ℕ arithmetic -/
def jacT (p t : ℕ) : ℤ :=
  ∑ x ∈ Finset.range p, (if (x ^ 3 + p * p * p - t * x) % p = 0 then 0
    else if ∃ y ∈ Finset.range p, (y * y) % p = (x ^ 3 + p * p * p - t * x) % p then 1 else -1)

set_option maxRecDepth 200000 in
theorem two_square_identity_small :
    (jacT 5 1 / 2) ^ 2 + (jacT 5 2 / 2) ^ 2 = 5 ∧
    (jacT 13 1 / 2) ^ 2 + (jacT 13 2 / 2) ^ 2 = 13 ∧
    (jacT 17 1 / 2) ^ 2 + (jacT 17 3 / 2) ^ 2 = 17 ∧
    (jacT 29 1 / 2) ^ 2 + (jacT 29 2 / 2) ^ 2 = 29 ∧
    (jacT 37 1 / 2) ^ 2 + (jacT 37 2 / 2) ^ 2 = 37 ∧
    (jacT 41 1 / 2) ^ 2 + (jacT 41 3 / 2) ^ 2 = 41 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
