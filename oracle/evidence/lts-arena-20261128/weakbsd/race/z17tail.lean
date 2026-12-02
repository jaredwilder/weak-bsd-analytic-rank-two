
/- /solve#3 step 19 kbk r1: CONJUGATION preserves normalization (a+bi normalized ⇒ a-bi normalized, since
   b even ⇒ 2b ≡ 0 mod 4), so gaussS n is closed under star. -/
lemma normdG_star {z : GaussianInt} (hz : NormdG z) : NormdG (star z) := by
  unfold NormdG Normd at *
  simp only [Zsqrtd.re_star, Zsqrtd.im_star]
  omega

lemma star_mem_gaussS {n : ℕ} {z : GaussianInt} (hz : z ∈ gaussS n) : star z ∈ gaussS n := by
  rw [gaussS, Finset.mem_image] at hz ⊢
  obtain ⟨ab, hab, rfl⟩ := hz
  refine ⟨(ab.1, -ab.2), ?_, rfl⟩
  rw [mem_hcS] at hab ⊢
  obtain ⟨h1, h2⟩ := hab
  refine ⟨by simpa using h1, ?_⟩
  unfold Normd at h2 ⊢
  simp only
  omega

#print axioms star_mem_gaussS
