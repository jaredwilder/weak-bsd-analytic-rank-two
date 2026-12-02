
/- /solve run 6 step 19 kbk round 1: hm and hrec DISCHARGED from the race agent's z30 lemmas.
WeakBSD E32 now rests on hprime at odd primes ONLY. -/
theorem hm6 : hcA6.IsMultiplicative := hcM_isMultiplicative

theorem hrec6 : ∀ p, p.Prime → p ≠ 2 → ∀ k, hcA6 (p ^ (k + 2)) =
    hcA6 p * hcA6 (p ^ (k + 1)) - (p : ℤ) * hcA6 (p ^ k) :=
  fun p hp hp2 k => hc_rec_odd p hp hp2 k

theorem E32_weakBSD_close6 (hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_close5 hm6 hprime hrec6

#print axioms E32_weakBSD_close6
