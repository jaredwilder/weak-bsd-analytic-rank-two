import FormalConjectures.Millennium.BSD
/-! sign of a_p(E32): for p ≡ 1 mod 4, (0,0) = 2Q in E(F_p) (since -1 and 1 are squares), so Z/2 × Z/4 ⊆ E(F_p)
and 8 | #E(F_p). Then a_p ≡ p + 1 mod 8, which with |a_p| = 2|a| (a odd, s28) fixes the sign.
Evidence shot: 8 ∣ #E(F_p) and a_p ≡ p+1 mod 8 at every p ≡ 1 mod 4 below 100; and the sign rule
a_p = Hecke coefficient is exactly the residue condition. -/

def cnt (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter (fun xy => (xy.2 ^ 2) % p = (xy.1 ^ 3 + p * p * p - xy.1) % p)).card + 1

set_option maxRecDepth 200000 in
theorem eight_dvd_card_small :
    8 ∣ cnt 5 ∧ 8 ∣ cnt 13 ∧ 8 ∣ cnt 17 ∧ 8 ∣ cnt 29 ∧ 8 ∣ cnt 37 ∧ 8 ∣ cnt 41 ∧
    8 ∣ cnt 53 ∧ 8 ∣ cnt 61 ∧ 8 ∣ cnt 73 ∧ 8 ∣ cnt 89 ∧ 8 ∣ cnt 97 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
