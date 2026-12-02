import FormalConjectures.Millennium.BSD
/-! /solve step 12 (/thinkbigger): the Hecke side of y² = x³ - x vanishes at EVERY p ≡ 3 mod 4 (no α = a + bi
with N α = p exists), for any search box - half of all primes, in general. -/

/-- Hecke coefficient over the box [-B, B]², general B. -/
def heckeCoeffB (B : ℤ) (p : ℕ) : ℤ :=
  ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (p : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum
    (fun ab => ab.1)

lemma sq_add_sq_mod_four_ne_three (a b : ℤ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with h | h | h | h <;> rcases hb with g | g | g | g <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h, g]

theorem heckeCoeff_eq_zero_of_mod_four (B : ℤ) {p : ℕ} (hp : p % 4 = 3) : heckeCoeffB B p = 0 := by
  unfold heckeCoeffB
  rw [Finset.sum_eq_zero]
  intro ab hab
  rw [Finset.mem_filter] at hab
  exfalso
  apply sq_add_sq_mod_four_ne_three ab.1 ab.2
  rw [hab.2.1]; omega
