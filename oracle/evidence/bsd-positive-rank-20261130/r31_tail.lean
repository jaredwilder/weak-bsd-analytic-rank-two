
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
