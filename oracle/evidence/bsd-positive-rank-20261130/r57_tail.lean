

/- /solve#3 step 1: THE E5 CLOSE with RANK discharged by the race agent's E5_rank_one_final.
Only open input left: the ε = -1 self-dual WeakFEPair (PAIR). -/
theorem E5R_E_eq : E5R.E = E5Q.toAffine := by
  unfold E5R.E E5Q; norm_num

theorem E5_weakBSD_of_pair (P : WeakFEPair ℂ) (G : ℂ → ℂ)
    (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1)
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = E5Q.toAffine.LSeries s)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : MeasureTheory.IntegrableOn (fun t => Real.log t * F t) (Set.Ioi 0))
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, ((E5Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-((2 * Real.pi / Real.sqrt 800) * (k + 1) * t))) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E5Q.toAffine :=
  E5_weakBSD_of_pair_and_rank P G hfg h0 hg hk he hG hG1 hmatch F hF hFE hint hser
    (by rw [← E5R_E_eq]; exact E5_rank_one_final)

#print axioms E5_weakBSD_of_pair
