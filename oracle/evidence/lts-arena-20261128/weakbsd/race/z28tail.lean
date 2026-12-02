
/- /solve#4 step 10 (/thinkbigger): MULTIPLICATIVITY FROM SPLITTING - if every normalized w of norm mn
   (m,n coprime) factors as u·v (u ∈ gaussS m, v ∈ gaussS n), then hc (mn) = hc m · hc n. -/
theorem hc_mul_of_split {m n : ℕ} (hmn : Nat.Coprime m n)
    (hsurj : ∀ w ∈ gaussS (m * n), ∃ u ∈ gaussS m, ∃ v ∈ gaussS n, w = u * v) :
    hc (m * n) = hc m * hc n := by
  have hset : gaussS (m * n) = (gaussS m ×ˢ gaussS n).image (fun uv => uv.1 * uv.2) := by
    ext w
    rw [Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨u, hu, v, hv, rfl⟩ := hsurj w hw
      exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, huv, rfl⟩
      rw [Finset.mem_product] at huv
      obtain ⟨Nu, Du⟩ := gaussS_spec huv.1
      obtain ⟨Nv, Dv⟩ := gaussS_spec huv.2
      apply mem_gaussS_of _ (normdG_mul Du Dv)
      rw [Zsqrtd.norm_mul, Nu, Nv]; push_cast; ring
  have hinj : Set.InjOn (fun uv : GaussianInt × GaussianInt => uv.1 * uv.2)
      (gaussS m ×ˢ gaussS n : Finset _) := by
    rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at huv huv'
    obtain ⟨e1, e2⟩ := mul_injective_normd hmn huv.1 huv'.1 huv.2 huv'.2 h
    rw [e1, e2]
  rw [hc_eq_gauss, hset, Finset.sum_image hinj, Finset.sum_product, hc_eq_gauss, hc_eq_gauss,
    Finset.sum_mul_sum]
  have him := sum_im_gaussS n
  have hterm : ∀ u v : GaussianInt, (u * v).re = u.re * v.re - u.im * v.im := by
    intro u v; rw [Zsqrtd.re_mul]; ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, him, mul_zero, Finset.sum_const_zero,
    sub_zero]

#print axioms hc_mul_of_split
