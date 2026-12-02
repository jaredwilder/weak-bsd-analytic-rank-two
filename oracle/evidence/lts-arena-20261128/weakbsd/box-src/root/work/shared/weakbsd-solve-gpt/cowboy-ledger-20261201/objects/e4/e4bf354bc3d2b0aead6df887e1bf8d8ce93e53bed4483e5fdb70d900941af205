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

/-- the sign lemma, pure arithmetic: if a is odd, c = ±2a, and c ≡ p + 1 mod 8 where p = a² + b² (b even),
then c is determined: c = 2a exactly when a + b ≡ 1 mod 4 (choosing the sign of b accordingly). -/
theorem sign_from_mod8 (a b c : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 0) (hab : (a + b) % 4 = 1)
    (hc : c = 2 * a ∨ c = -2 * a) (h8 : (c - (a ^ 2 + b ^ 2 + 1)) % 8 = 0) : c = 2 * a := by
  rcases hc with h | h
  · exact h
  · exfalso
    subst h
    obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
    have : (-2 * a - (a ^ 2 + (2 * k) ^ 2 + 1)) % 8 = 0 := h8
    have ha' : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases ha' with h1 | h1 | h1 | h1 <;> rcases hk with h2 | h2 | h2 | h2 <;>
      · have e : a = 8 * (a / 8) + a % 8 := (Int.ediv_add_emod a 8).symm
        have f : k = 4 * (k / 4) + k % 4 := (Int.ediv_add_emod k 4).symm
        rw [h1] at e; rw [h2] at f
        rw [e, f] at this hab
        ring_nf at this hab
        omega
