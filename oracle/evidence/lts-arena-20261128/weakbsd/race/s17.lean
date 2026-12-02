import FormalConjectures.Millennium.BSD
/-! /solve step 11 (/impossible): the Hecke side of y² = x³ - x at small primes.
c(p) = Σ_{a²+b²=p, a odd, b even, a+b ≡ 1 mod 4} 2a  (= α + ᾱ over normalized generators α ≡ 1 mod (2+2i))
must equal a_p = p + 1 - #E(F_p). -/

def heckeCoeff (p : ℕ) : ℤ :=
  ((Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (p : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum
    (fun ab => ab.1)

/-- #E(F_p) for y² = x³ - x: affine solutions mod p plus the point at infinity (ℕ arithmetic, x³ ≥ x). -/
def cnt (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter (fun xy => (xy.2 ^ 2) % p = (xy.1 ^ 3 - xy.1) % p)).card + 1

theorem hecke_matches_points :
    heckeCoeff 3 = 3 + 1 - (cnt 3 : ℤ) ∧ heckeCoeff 5 = 5 + 1 - (cnt 5 : ℤ) ∧
    heckeCoeff 7 = 7 + 1 - (cnt 7 : ℤ) ∧ heckeCoeff 11 = 11 + 1 - (cnt 11 : ℤ) ∧
    heckeCoeff 13 = 13 + 1 - (cnt 13 : ℤ) ∧ heckeCoeff 17 = 17 + 1 - (cnt 17 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

-- positive control against the peer's numbers (jspace5): a_5 = -2, a_13 = 6, a_3 = 0
example : heckeCoeff 5 = -2 ∧ heckeCoeff 13 = 6 ∧ heckeCoeff 3 = 0 := by decide
-- negative control: the wrong residue condition (a+b ≡ 3 mod 4) gives the opposite sign at 5
example : ((Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4).filter (fun ab =>
    ab.1 ^ 2 + ab.2 ^ 2 = 5 ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 3)).sum (fun ab => ab.1) = 2 := by
  decide
