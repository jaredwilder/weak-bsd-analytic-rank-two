
/- /solve run 6 step 3 (/jspace): CORRECTED analytic wall. Numerically mellin(E32K) = (1/4)·Γ(s)(π/16)^(-s)·L_hc
(ratio 0.250000000001896 at s=3), so the true normalization carries a factor 4: G(s) = 4·e^{cs}/Γ(s). -/
theorem E32_weakBSD_close4 (c : ℂ) (hm : hcA6.IsMultiplicative)
    (hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p)
    (hrec : ∀ p, p.Prime → p ≠ 2 → ∀ k, hcA6 (p ^ (k + 2)) =
      hcA6 p * hcA6 (p ^ (k + 1)) - (p : ℤ) * hcA6 (p ^ k))
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * (4 * Gnorm c s) = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  have hA : ∀ n : ℕ, E32R.E.LFunction n = hc n := by
    intro n
    rw [E32R_LFunction_eq]
    refine E32_wallA hcA6 hm (fun p hp => ?_) (fun p hp k => ?_) n
    · by_cases h2 : p = 2
      · subst h2
        have a := E32_LFunction_ppow_zero 1 le_rfl
        rw [pow_one] at a
        rw [a]; show (0 : ℤ) = hc 2; rw [hc_even (by decide)]
      · exact hprime p hp h2
    · by_cases h2 : p = 2
      · subst h2
        show hc (2 ^ (k + 2)) = hc 2 * hc (2 ^ (k + 1)) - (if (2 : ℕ) = 2 then 0 else 2) * hc (2 ^ k)
        rw [hc_even ⟨2 ^ (k + 1), by ring⟩, hc_even (by decide : Even 2)]; simp
      · rw [if_neg h2]; exact hrec p hp h2 k
  refine E32_weakBSD_of_normalization (G := fun s => 4 * Gnorm c s)
    ((Gnorm_differentiable c).const_mul 4) (mul_ne_zero (by norm_num) (Gnorm_one_ne_zero c)) ?_
  intro s hs
  rw [hB s hs]
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  simp only [Function.comp_apply, hA n]

#print axioms E32_weakBSD_close4
