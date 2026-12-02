
/- /solve run 6 step 18 (/thinkbigger): THE CLOSE WITH THE ANALYTIC WALL DISCHARGED.
WeakBSD E32 now rests only on the hc arithmetic at odd primes. -/
theorem E32_weakBSD_close5 (hm : hcA6.IsMultiplicative)
    (hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p)
    (hrec : ∀ p, p.Prime → p ≠ 2 → ∀ k, hcA6 (p ^ (k + 2)) =
      hcA6 p * hcA6 (p ^ (k + 1)) - (p : ℤ) * hcA6 (p ^ k)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_close4 (Complex.log ((Real.pi / 16 : ℝ) : ℂ)) hm hprime hrec (fun s hs => E32_hB hs)

#print axioms E32_weakBSD_close5
