
/- /solve#3 step 14 (/thinkbigger): COPRIME NORMS => COPRIME GAUSSIAN INTEGERS (Bezout through u·ū = N u),
   so u ∣ u'v' with N u, N v' coprime forces u ∣ u' - the divisibility step of hc multiplicativity. -/
theorem isCoprime_of_norm_coprime {u v : GaussianInt}
    (h : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v)) : IsCoprime u v := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨(a : GaussianInt) * star u, (b : GaussianInt) * star v, ?_⟩
  have h1 := Zsqrtd.norm_eq_mul_conj u
  have h2 := Zsqrtd.norm_eq_mul_conj v
  have h3 : ((a * Zsqrtd.norm u + b * Zsqrtd.norm v : ℤ) : GaussianInt) = 1 := by rw [hab]; simp
  push_cast at h3
  rw [h1, h2] at h3
  linear_combination h3

theorem dvd_of_dvd_mul_coprime_norm {u u' v' : GaussianInt} (h : u ∣ u' * v')
    (hc : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v')) : u ∣ u' :=
  (isCoprime_of_norm_coprime hc).dvd_of_dvd_mul_right h

#print axioms dvd_of_dvd_mul_coprime_norm
