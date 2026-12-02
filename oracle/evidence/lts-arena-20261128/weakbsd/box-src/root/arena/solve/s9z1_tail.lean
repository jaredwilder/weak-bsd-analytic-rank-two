
/- 36a1 FINAL ASSEMBLY (conditional on the last named arithmetic facts + rank 0). Everything analytic,
   the prime values for p >= 5, the Euler-product wall and the normalization are CLEAN pieces above. -/
theorem C36R_LSeries_eq (hA : ∀ n : ℕ, C36Q.LFunction n = c36 n) (s : ℂ) :
    C36R.E.LSeries s = LSeries (fun n => (c36 n : ℂ)) s := by
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  show ((C36Q.LFunction n : ℤ) : ℂ) = _
  rw [hA n]

theorem C36_weakBSD_of_arith (hrank : Module.finrank ℤ C36R.E.Point = 0)
    (c : ArithmeticFunction ℤ) (hc : ∀ n, c n = c36 n) (hm : c.IsMultiplicative)
    (hrec : ∀ p, p.Prime → ∀ k, c (p ^ (k + 2)) =
      c p * c (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c (p ^ k))
    (hbad : ∀ p, p = 2 ∨ p = 3 → ∀ k, 1 ≤ k → C36Q.LFunction (p ^ k) = 0)
    (hc23 : c36 2 = 0 ∧ c36 3 = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD C36R.E := by
  have hprime : ∀ p, p.Prime → C36Q.LFunction p = c p := by
    intro p hp
    rw [hc]
    by_cases h23 : p = 2 ∨ p = 3
    · have := hbad p h23 1 le_rfl
      rw [pow_one] at this
      rw [this]
      rcases h23 with rfl | rfl
      · exact hc23.1.symm
      · exact hc23.2.symm
    · push_neg at h23
      haveI : Fact p.Prime := ⟨hp⟩
      have h5 : 5 ≤ p := by
        have := hp.two_le
        rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h | h
        · exact absurd h h23.1
        · exact absurd h h23.2
        · exact absurd hp (by rw [h]; decide)
        · exact h
      exact c36_hprime_ge5 p h5
  have hA0 := C36_wallA hbad c hm hprime hrec
  have hA : ∀ n : ℕ, C36Q.LFunction n = c36 n := fun n => by rw [hA0 n, hc]
  refine C36_weakBSD_of_walls hrank (G := GnormC36) ?_ ?_ ?_
  · unfold GnormC36
    exact ((differentiable_const _).mul ((differentiable_id.const_mul _).cexp)).mul
      Complex.differentiable_one_div_Gamma
  · unfold GnormC36
    rw [Complex.Gamma_one, inv_one, mul_one]
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  · intro s hs
    rw [C36_hB hs, C36R_LSeries_eq hA]

#print axioms C36_weakBSD_of_arith
