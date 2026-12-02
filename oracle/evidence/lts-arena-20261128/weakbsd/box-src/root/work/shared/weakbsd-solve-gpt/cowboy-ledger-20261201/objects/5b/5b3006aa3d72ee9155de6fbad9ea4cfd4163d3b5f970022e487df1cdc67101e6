import Mathlib

/-! /solve#2 step 3: THE PRIME-POWER TWIST STEP. Two sequences obeying the same Hecke recursion
u(k+2) = a_p·u(k+1) - p·u(k) and v(k+2) = (e·a_p)·v(k+1) - p·v(k) with u 0 = v 0 = 1, u 1 = a_p, v 1 = e·a_p
and e² = 1 satisfy v k = e^k · u k for every k. Feeds twist_of_prime_powers (t3_r27) from twist_charsum (t3_r12). -/

theorem hecke_twist {R : Type*} [CommRing R] (ap p e : R) (he : e * e = 1) (u v : ℕ → R)
    (hu0 : u 0 = 1) (hu1 : u 1 = ap) (hu : ∀ k, u (k + 2) = ap * u (k + 1) - p * u k)
    (hv0 : v 0 = 1) (hv1 : v 1 = e * ap) (hv : ∀ k, v (k + 2) = (e * ap) * v (k + 1) - p * v k) :
    ∀ k, v k = e ^ k * u k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [hu0, hv0]
    | 1 => simp [hu1, hv1]
    | k + 2 =>
      rw [hv, hu, ih (k + 1) (by omega), ih k (by omega)]
      have he2 : e ^ (k + 2) = e ^ k * (e * e) := by ring
      have he1 : e ^ (k + 1) = e ^ k * e := by ring
      rw [he2, he1, he]
      ring_nf
      rw [show e ^ 2 = e * e by ring, he]
      ring
