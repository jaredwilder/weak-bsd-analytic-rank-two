import Mathlib

/-! LCMom1 (615217b5, cowboy ride volley 20): THE FUNCTIONAL EQUATION ON DERIVATIVES AT THE CENTRE.
If Λ(2 - s) = w Λ(s) for all s, then for every n:  (-1)^n Λ^(n)(1) = w Λ^(n)(1).
So Λ^(n)(1) = 0 whenever (-1)^n ≠ w.
Use: Λ = the completed L-function of an elliptic curve, w = (-1)^rank, Λ^(n)(1) = the n-th log-moment of the
modular form on the imaginary axis. All moments of the wrong parity vanish. -/

namespace FullBSDQ.LCMom

theorem iteratedDeriv_fe (Λ : ℂ → ℂ) (w : ℂ) (hfe : ∀ s : ℂ, Λ (2 - s) = w * Λ s) (n : ℕ) :
    (-1 : ℂ) ^ n * iteratedDeriv n Λ 1 = w * iteratedDeriv n Λ 1 := by
  have h1 : (fun s : ℂ => Λ (2 + -s)) = fun s : ℂ => w * Λ s :=
    funext (fun s => by rw [← sub_eq_add_neg]; exact hfe s)
  have h2 : iteratedDeriv n (fun s : ℂ => Λ (2 + -s)) 1 = iteratedDeriv n (fun s : ℂ => w * Λ s) 1 := by
    rw [h1]
  rw [iteratedDeriv_comp_neg n (fun x : ℂ => Λ (2 + x)) 1, iteratedDeriv_comp_const_add,
    iteratedDeriv_const_mul_field] at h2
  have e : (2 : ℂ) + -1 = 1 := by norm_num
  have h3 : (-1 : ℂ) ^ n • iteratedDeriv n Λ (2 + -1) = w * iteratedDeriv n Λ 1 := h2
  rw [e, smul_eq_mul] at h3
  exact h3

theorem iteratedDeriv_eq_zero_of_fe (Λ : ℂ → ℂ) (w : ℂ) (hfe : ∀ s : ℂ, Λ (2 - s) = w * Λ s) (n : ℕ)
    (hn : (-1 : ℂ) ^ n ≠ w) : iteratedDeriv n Λ 1 = 0 := by
  have h := iteratedDeriv_fe Λ w hfe n
  have h2 : ((-1 : ℂ) ^ n - w) * iteratedDeriv n Λ 1 = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) hn
  · exact h3

/-- Powers of -1 with exponents of different parity are different. -/
theorem neg_one_pow_ne_of_odd_add (j r : ℕ) (h : Odd (j + r)) : (-1 : ℂ) ^ j ≠ (-1 : ℂ) ^ r := by
  intro heq
  have h1 : (-1 : ℂ) ^ (j + r) = -1 := h.neg_one_pow
  rw [pow_add, heq, ← pow_add, ← two_mul, pow_mul] at h1
  norm_num at h1

end FullBSDQ.LCMom

#print axioms FullBSDQ.LCMom.iteratedDeriv_eq_zero_of_fe
#print axioms FullBSDQ.LCMom.neg_one_pow_ne_of_odd_add
