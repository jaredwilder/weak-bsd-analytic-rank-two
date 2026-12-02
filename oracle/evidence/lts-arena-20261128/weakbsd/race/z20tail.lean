
/- /solve#4 step 2 (/thinkbigger): TWO-SQUARES UNIQUENESS on the Hecke side - any p = x² + y² with x odd,
   y even has x = ± Re z for the normalized z of norm p. (Feeds Jacobsthal: S(1)/2 is such an x.) -/
lemma toG_mem_gaussS {n : ℕ} {x y : ℤ} (h : x ^ 2 + y ^ 2 = (n : ℤ)) (hN : Normd x y) :
    toG (x, y) ∈ gaussS n :=
  Finset.mem_image_of_mem toG ((mem_hcS n (x, y)).mpr ⟨h, hN⟩)

theorem two_sq_odd_eq {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) {x y : ℤ}
    (h : x ^ 2 + y ^ 2 = (p : ℤ)) (hx : x % 2 = 1) (hy : y % 2 = 0) : x = z.re ∨ x = -z.re := by
  have hxy : (x + y) % 2 = 1 := by omega
  rcases exists_normalized_rotation x y hxy with hN | hN | hN | hN
  · left
    rcases gaussS_prime_unique hp hz (toG_mem_gaussS h hN) with e | e
    · have := congrArg Zsqrtd.re e; simpa [toG] using this
    · have := congrArg Zsqrtd.re e; simpa [toG, Zsqrtd.re_star] using this
  · exfalso; unfold Normd at hN; omega
  · right
    have h' : (-x) ^ 2 + (-y) ^ 2 = (p : ℤ) := by linarith [h]
    rcases gaussS_prime_unique hp hz (toG_mem_gaussS h' hN) with e | e
    · have := congrArg Zsqrtd.re e; simp [toG] at this; linarith
    · have := congrArg Zsqrtd.re e; simp [toG, Zsqrtd.re_star] at this; linarith
  · exfalso; unfold Normd at hN; omega

#print axioms two_sq_odd_eq
