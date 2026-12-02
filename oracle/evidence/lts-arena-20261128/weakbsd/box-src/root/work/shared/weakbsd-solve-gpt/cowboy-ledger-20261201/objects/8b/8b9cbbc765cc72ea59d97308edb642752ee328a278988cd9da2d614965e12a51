import FormalConjectures.WeakBSDPriv.E32Close
open Finset

def c36 (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)).sum (fun ab => ab.1)

theorem c36_inert (p : ℕ) (h3 : p % 3 = 2) : c36 p = 0 := by
  unfold c36
  apply Finset.sum_eq_zero
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨_, h1, h2, _⟩ := hab
  exfalso
  have e : (ab.1 ^ 2 + 3 * ab.2 ^ 2) % 3 = 1 := by
    simp [pow_two, Int.add_emod, Int.mul_emod, h2]
  rw [h1] at e
  omega

theorem cbrt_inert (p : ℕ) [hp : Fact p.Prime] (h3 : p % 3 = 2) (x : ZMod p) :
    (x ^ 3) ^ (2 * (p / 3) + 1) = x := by
  have hp' : 2 * p - 1 = 3 * (2 * (p / 3) + 1) := by omega
  rw [← pow_mul, ← hp']
  have h1 : x ^ p = x := ZMod.pow_card x
  have h2 : 2 * p - 1 = p + (p - 1) := by have := hp.out.two_le; omega
  rw [h2, pow_add, h1]
  have h3' : x * x ^ (p - 1) = x ^ p := by
    rw [← pow_succ']; congr 1; have := hp.out.two_le; omega
  rw [h3', h1]

theorem card_inert (p : ℕ) [hp : Fact p.Prime] (h3 : p % 3 = 2) :
    (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card = p := by
  set e := 2 * (p / 3) + 1
  have hinj : Function.Injective (fun x : ZMod p => x ^ 3) := by
    intro a b h
    have := congrArg (fun z => z ^ e) h
    simp only at this
    rwa [cbrt_inert p h3, cbrt_inert p h3] at this
  have hsurj := Finite.injective_iff_surjective.mp hinj
  have hcb : ∀ z : ZMod p, (z ^ e) ^ 3 = z := by
    intro z
    obtain ⟨w, rfl⟩ := hsurj z
    simp only
    rw [cbrt_inert p h3]
  have hset : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1)
      = univ.image (fun y : ZMod p => ((y ^ 2 - 1) ^ e, y)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨y, ?_, rfl⟩
      rw [show y ^ 2 - 1 = x ^ 3 by rw [h]; ring, cbrt_inert p h3]
    · rintro ⟨y', h1, rfl⟩
      rw [← h1, hcb]; ring
  rw [hset, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), card_univ, ZMod.card]

theorem c36_prime_inert (p : ℕ) [Fact p.Prime] (h3 : p % 3 = 2) :
    c36 p = (p : ℤ) - ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card : ℤ) := by
  rw [c36_inert p h3, card_inert p h3]; ring

#print axioms c36_prime_inert
