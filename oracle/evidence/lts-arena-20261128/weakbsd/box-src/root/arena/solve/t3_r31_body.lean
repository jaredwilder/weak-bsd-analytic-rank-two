section TwistPart
open ArithmeticFunction

/-! /solve#2 step 2: W2(b) GENERAL. A twist of a multiplicative coefficient sequence is decided on prime
powers: if b(p^k) = χ(p)^k · a(p^k) for every prime power, then b(n) = χ(n) · a(n) for every n. With
twist_charsum (a_p level) and the Hecke recursion this gives the full L-series coefficient match for every E_n. -/

theorem twist_of_prime_powers {R : Type*} [CommRing R] {a b : ArithmeticFunction R} (χ : ℕ →* R)
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative)
    (hpp : ∀ p k : ℕ, p.Prime → b (p ^ k) = χ p ^ k * a (p ^ k)) (n : ℕ) (hn : n ≠ 0) :
    b n = χ n * a n := by
  set c : ArithmeticFunction R := ⟨fun m => if m = 0 then 0 else χ m * a m, by simp⟩ with hc
  have hcm : c.IsMultiplicative := by
    refine ⟨by simp [c, ha.map_one], fun {m n} hmn => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [c]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c]
    simp [c, Nat.mul_ne_zero hm.ne' hn.ne', hm.ne', hn.ne', ha.map_mul_of_coprime hmn]
    ring
  have heq : b = c := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers b hb c hcm]
    intro p k hp
    simp only [c, coe_mk, pow_ne_zero k hp.ne_zero, if_false, map_pow]
    exact hpp p k hp
  rw [heq]
  simp [c, hn]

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

/-- /solve#2 step 4: THE COEFFICIENT TWIST, COMPOSED. Multiplicative a, b with b(p^k) given at bad primes as
χ(p)^k a(p^k), and at good primes both obeying the Hecke recursion with traces a_p and χ(p) a_p (χ(p)² = 1):
then b = χ · a everywhere. Feeds the E_n = twist-of-32a coefficient match from point counts. -/
theorem twist_of_hecke {R : Type*} [CommRing R] {a b : ArithmeticFunction R} (χ : ℕ →* R)
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative) (good : ℕ → Prop) (q : ℕ → R)
    (hsq : ∀ p, p.Prime → good p → χ p * χ p = 1)
    (hag : ∀ p k, p.Prime → good p → a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - q p * a (p ^ k))
    (hbg : ∀ p k, p.Prime → good p → b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - q p * b (p ^ k))
    (hp1 : ∀ p, p.Prime → good p → b p = χ p * a p)
    (hbad : ∀ p k, p.Prime → ¬ good p → b (p ^ k) = χ p ^ k * a (p ^ k))
    (n : ℕ) (hn : n ≠ 0) : b n = χ n * a n := by
  refine twist_of_prime_powers χ ha hb (fun p k hp => ?_) n hn
  by_cases hg : good p
  · have := hecke_twist (a p) (q p) (χ p) (hsq p hp hg) (fun k => a (p ^ k)) (fun k => b (p ^ k))
      (by simp [ha.map_one]) (by simp) (fun k => hag p k hp hg)
      (by simp [hb.map_one]) (by simp [hp1 p hp hg]) (fun k => by rw [hbg p k hp hg, hp1 p hp hg]) k
    exact this
  · exact hbad p k hp hg
end TwistPart

/-- /solve#2 step 6: THE TWIST ON MATHLIB'S LFunction. For any two curves E, E' over ℚ and any ±1 character χ:
if both LFunctions obey the Hecke recursion at good primes with E.LFunction p = χ p · E'.LFunction p there, and
the bad prime powers twist correctly, then E.LFunction n = χ n · E'.LFunction n for every n ≠ 0.
(Multiplicativity is the peers' WeierstrassCurve.LFunction_isMultiplicative.) -/
theorem LFunction_twist (E E' : WeierstrassCurve ℚ) (χ : ℕ →* ℤ) (good : ℕ → Prop) (q : ℕ → ℤ)
    (hsq : ∀ p, p.Prime → good p → χ p * χ p = 1)
    (hrec : ∀ p k, p.Prime → good p →
      E'.LFunction (p ^ (k + 2)) = E'.LFunction p * E'.LFunction (p ^ (k + 1)) - q p * E'.LFunction (p ^ k))
    (hrec' : ∀ p k, p.Prime → good p →
      E.LFunction (p ^ (k + 2)) = E.LFunction p * E.LFunction (p ^ (k + 1)) - q p * E.LFunction (p ^ k))
    (hp1 : ∀ p, p.Prime → good p → E.LFunction p = χ p * E'.LFunction p)
    (hbad : ∀ p k, p.Prime → ¬ good p → E.LFunction (p ^ k) = χ p ^ k * E'.LFunction (p ^ k))
    (n : ℕ) (hn : n ≠ 0) : E.LFunction n = χ n * E'.LFunction n :=
  twist_of_hecke χ (WeierstrassCurve.LFunction_isMultiplicative E')
    (WeierstrassCurve.LFunction_isMultiplicative E) good q hsq hrec hrec' hp1 hbad n hn
