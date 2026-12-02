import FormalConjectures.Millennium.BSD
/-! /solve step 14 (/thinkbigger): for EVERY odd prime p, #{(x,y) ∈ F_p² : y² = x³ - x} = p + Σ_x χ(x³ - x)
(the Jacobsthal sum). So a_p(E32) = -Σ_x χ(x³-x) everywhere, and the whole Hecke match reduces to one classical
identity: Jacobsthal(p) = -2a for p = a² + b², a odd, a + b ≡ 1 mod 4. -/
open Finset

theorem card_affine_E32_jacobsthal (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ)
      = p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 - x) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 - x)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  simp [ZMod.card]; ring

/-- the Jacobsthal sum, computable, for the decide checks -/
def jac (p : ℕ) : ℤ :=
  ∑ x ∈ Finset.range p, (if (x ^ 3 + p * p - x) % p = 0 then 0
    else if ∃ y ∈ Finset.range p, (y * y) % p = (x ^ 3 + p * p - x) % p then 1 else -1)

def heckeC (p : ℕ) : ℤ :=
  ((Finset.Icc (-7 : ℤ) 7 ×ˢ Finset.Icc (-7 : ℤ) 7).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (p : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum
    (fun ab => ab.1)

/-- the classical identity, checked at the first p ≡ 1 mod 4: -Jacobsthal(p) = Hecke coefficient -/
theorem jacobsthal_eq_hecke_small :
    -jac 5 = heckeC 5 ∧ -jac 13 = heckeC 13 ∧ -jac 17 = heckeC 17 ∧ -jac 29 = heckeC 29 ∧
    -jac 37 = heckeC 37 ∧ -jac 41 = heckeC 41 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
