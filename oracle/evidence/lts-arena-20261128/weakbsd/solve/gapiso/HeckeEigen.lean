import Mathlib

/-!
# (Z) exact zero, link 1 of Manin-Drinfeld: the Hecke eigen-identity from coefficients alone
(/solve step 11 /impossible, Claude Opus 5.5)

Manin-Drinfeld integrality (L(f,1)/period in (1/(1+p-a_p)) Z) starts from T_p f = a_p f. On q-expansions:
coefficient m of T_p f is a(pm) + p·a(m/p)·[p | m]. This theorem proves T_p f = a_p f for EVERY
multiplicative coefficient sequence with the good-prime Hecke recursion - E32's, E41's, E34's - no
modularity input. Next links: integrate along {k/p, ∞}, then move k/p to 0 by Γ0(N).
-/

namespace HeckeEigen

/-- **Hecke eigen-identity, coefficient form.** -/
theorem tp_eigen (a : ℕ → ℂ) (p : ℕ) (hp : p.Prime)
    (hmul : ∀ u v : ℕ, Nat.Coprime u v → a (u * v) = a u * a v)
    (hrec : ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - p * a (p ^ k))
    (m : ℕ) (hm : 0 < m) :
    a (p * m) + (if p ∣ m then (p : ℂ) * a (m / p) else 0) = a p * a m := by
  obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hcop : ∀ j, Nat.Coprime (p ^ j) u := fun j =>
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).mpr hu)
  cases k with
  | zero =>
    have hnd : ¬ p ∣ p ^ 0 * u := by simpa using hu
    rw [if_neg hnd, add_zero, pow_zero, one_mul]
    exact hmul p u (by simpa using hcop 1)
  | succ j =>
    have hd : p ∣ p ^ (j + 1) * u := Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero j)) u
    rw [if_pos hd]
    have e1 : p * (p ^ (j + 1) * u) = p ^ (j + 2) * u := by ring
    have e2 : p ^ (j + 1) * u / p = p ^ j * u := by
      rw [pow_succ, mul_comm (p ^ j) p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [e1, e2, hmul _ _ (hcop _), hmul _ _ (hcop _), hmul _ _ (hcop _), hrec j]
    ring

end HeckeEigen

#print axioms HeckeEigen.tp_eigen
