import FormalConjectures.Millennium.BSD

/-! /solve run 4 step 6 (/thinkbigger): the UNIQUENESS lemma that closes wall (c) once both sides
are multiplicative. Two multiplicative arithmetic functions that agree at every prime p and obey the
same second-order recursion at p (with the same c_p) are EQUAL. Hecke side vs E.LFunction side. -/

open ArithmeticFunction

theorem ppow_eq_of_recursion {f g : ArithmeticFunction ℤ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) {p : ℕ} (c : ℤ) (h1 : f p = g p)
    (rf : ∀ k, f (p ^ (k + 2)) = f p * f (p ^ (k + 1)) - c * f (p ^ k))
    (rg : ∀ k, g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - c * g (p ^ k)) :
    ∀ k, f (p ^ k) = g (p ^ k) := by
  have key : ∀ k, f (p ^ k) = g (p ^ k) ∧ f (p ^ (k + 1)) = g (p ^ (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨by simp [hf.map_one, hg.map_one], by simpa using h1⟩
    | succ k ih => exact ⟨ih.2, by rw [rf, rg, ih.1, ih.2, h1]⟩
  exact fun k => (key k).1

theorem eq_of_recursion {f g : ArithmeticFunction ℤ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) (c : ℕ → ℤ) (h1 : ∀ p, p.Prime → f p = g p)
    (rf : ∀ p, p.Prime → ∀ k, f (p ^ (k + 2)) = f p * f (p ^ (k + 1)) - c p * f (p ^ k))
    (rg : ∀ p, p.Prime → ∀ k, g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - c p * g (p ^ k)) :
    f = g :=
  (hf.eq_iff_eq_on_prime_powers f g hg).2 fun p k hp =>
    ppow_eq_of_recursion hf hg (c p) (h1 p hp) (rf p hp) (rg p hp) k
