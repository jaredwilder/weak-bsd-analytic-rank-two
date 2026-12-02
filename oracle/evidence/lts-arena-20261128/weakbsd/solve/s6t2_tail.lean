
/- /solve run 6 step 2 (/thinkbigger): the close with the prime 2 DISCHARGED - hypotheses only at odd p. -/
theorem E32_weakBSD_close_odd (c : ℂ) (hm : hcA6.IsMultiplicative)
    (hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p)
    (hrec : ∀ p, p.Prime → p ≠ 2 → ∀ k, hcA6 (p ^ (k + 2)) =
      hcA6 p * hcA6 (p ^ (k + 1)) - (p : ℤ) * hcA6 (p ^ k))
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  refine E32_weakBSD_close c hm (fun p hp => ?_) (fun p hp k => ?_) hB
  · by_cases h2 : p = 2
    · subst h2
      have a := E32_LFunction_ppow_zero 1 le_rfl
      rw [pow_one] at a
      rw [a]
      show (0 : ℤ) = hc 2
      rw [hc_even (by decide)]
    · exact hprime p hp h2
  · by_cases h2 : p = 2
    · subst h2
      show hc (2 ^ (k + 2)) = hc 2 * hc (2 ^ (k + 1)) - (if (2 : ℕ) = 2 then 0 else 2) * hc (2 ^ k)
      rw [hc_even ⟨2 ^ (k + 1), by ring⟩, hc_even (by decide : Even 2)]
      simp
    · rw [if_neg h2]; exact hrec p hp h2 k

#print axioms E32_weakBSD_close_odd
