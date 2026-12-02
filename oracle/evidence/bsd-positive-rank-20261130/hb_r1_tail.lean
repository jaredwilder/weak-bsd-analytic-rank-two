
/- /solve#3 En_hB (split with the main BSD session): the family completed L-function, uniform in n.
Port of the E13 lattice-Mellin chain (e13close.lean 14620-14880) from modulus 52 to N = 4n, weights χ_n.
Re s > 3/2 by summing over LATTICE POINTS (lattice_summable, E13Base), no coefficient bound. -/
section FamHB

/-- the twisted lattice summand of the family. -/
noncomputable def latn (n : ℕ) (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if normdN ab.1 ab.2 then ((jacobiSym (ab.1 ^ 2 + ab.2 ^ 2) n * ab.1 : ℤ) : ℂ) /
    (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℂ) ^ s else 0

theorem Gset_eq_filter (K : ℕ) : Gset K = (Fset K).filter (fun q => normdN q.1 q.2) := by
  ext p
  simp only [Finset.mem_filter, mem_Fset, mem_Gset]
  tauto

theorem latn_fiber (n : ℕ) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (s : ℂ) (m : ℕ) :
    ∑' b : (qNorm ⁻¹' {m} : Set (ℤ × ℤ)), latn n s b = LSeries.term (fun k => (W.LFunction k : ℂ)) s m := by
  rw [fiber_tsum_eq_sum m (latn n s)]
  have hpt : ∀ p ∈ Fset m, latn n s p =
      if normdN p.1 p.2 then ((jacobiSym (m : ℤ) n : ℂ) * (p.1 : ℂ)) / (m : ℂ) ^ s else 0 := by
    intro p hp
    rw [mem_Fset] at hp
    unfold latn
    split_ifs
    · rw [hp]; push_cast; ring
    · rfl
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, ← Gset_eq_filter, ← Finset.sum_div, ← Finset.mul_sum]
  rw [LSeries.term_def]
  split_ifs with hm
  · subst hm
    rw [show Gset 0 = ∅ by
      ext p; simp only [mem_Gset, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, -, -⟩, h2⟩
      have h2' : p.1 ^ 2 + p.2 ^ 2 = 0 := by simpa using h2
      have hp1 : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hp1
      omega]
    simp
  · congr 1
    have hc := hcQ_eq_sum m
    rw [hcQ_eq_hcE] at hc
    rw [hW m hm, hE m]
    push_cast
    rw [hc]

theorem lseries_latn (n : ℕ) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) {s : ℂ} (hs : Summable (latn n s)) :
    LSeries (fun m => (W.LFunction m : ℂ)) s = ∑' ab, latn n s ab := by
  have h := hs.hasSum.tsum_fiberwise qNorm
  simp only [latn_fiber n W E hW hE] at h
  exact h.tsum_eq

/-! ### one scaled block at modulus N, generic in the residue class (r, q), r odd -/

theorem odd_lin_ne (N a r : ℤ) (hN : N % 2 = 0) (hr : r % 2 = 1) : N * a + r ≠ 0 := by
  obtain ⟨k, hk⟩ : ∃ k, N = 2 * k := ⟨N / 2, by omega⟩
  intro h
  rw [hk, mul_assoc] at h
  generalize k * a = P at h
  omega

theorem blkN_summable (N : ℤ) (hN : 0 < N) {σ : ℝ} (hσ : 3 / 2 < σ) (r q : ℤ) :
    Summable fun mn : ℤ × ℤ => |((N * mn.2 + r : ℤ) : ℝ)| /
      ((((N * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((N * mn.1 + q : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![N * mn.2 + r, N * mn.1 + q]
  have hf : Function.Injective f := by
    intro x y h
    have h0 : N * x.2 + r = N * y.2 + r := by simpa [f] using congrFun h 0
    have h1 : N * x.1 + q = N * y.1 + q := by simpa [f] using congrFun h 1
    exact Prod.ext (mul_left_cancel₀ hN.ne' (by linarith)) (mul_left_cancel₀ hN.ne' (by linarith))
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

theorem blkN_term_scale (N : ℤ) (hN : 0 < N) (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / N : ℝ) : ℂ) / ((Real.pi * ((N : ℝ) ^ 2 * (y / N) ^ 2 + (N : ℝ) ^ 2 * (x / N) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / (N : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hrw : Real.pi * ((N : ℝ) ^ 2 * (y / N) ^ 2 + (N : ℝ) ^ 2 * (x / N) ^ 2) = Real.pi * (x ^ 2 + y ^ 2) := by
    field_simp
    ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  push_cast
  field_simp
  try ring

lemma blkN_norm_term (N : ℤ) (hN : 0 < N) (hNe : N % 2 = 0) (m a r q : ℤ) (hr : r % 2 = 1) {σ : ℝ} :
    ‖(((a : ℝ) + (r : ℝ) / N : ℝ) : ℂ)‖ /
        (Real.pi * ((N : ℝ) ^ 2 * ((m : ℝ) + (q : ℝ) / N) ^ 2 + (N : ℝ) ^ 2 * ((a : ℝ) + (r : ℝ) / N) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / N *
        (|((N * a + r : ℤ) : ℝ)| / ((((N * a + r : ℤ) : ℝ)) ^ 2 + (((N * m + q : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : 0 ≤ (((N * a + r : ℤ) : ℝ)) ^ 2 + (((N * m + q : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * ((N : ℝ) ^ 2 * ((m : ℝ) + (q : ℝ) / N) ^ 2 + (N : ℝ) ^ 2 * ((a : ℝ) + (r : ℝ) / N) ^ 2) =
      Real.pi * ((((N * a + r : ℤ) : ℝ)) ^ 2 + (((N * m + q : ℤ) : ℝ)) ^ 2) := by
    push_cast; field_simp; ring
  have habs : ‖(((a : ℝ) + (r : ℝ) / N : ℝ) : ℂ)‖ = |((N * a + r : ℤ) : ℝ)| / N := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (a : ℝ) + (r : ℝ) / N = (N * a + r) / N by field_simp, abs_div, abs_of_pos hNr]
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  have hne : ((N * a + r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast odd_lin_ne N a r hNe hr
  have hpos : 0 < (((N * a + r : ℤ) : ℝ)) ^ 2 + (((N * m + q : ℤ) : ℝ)) ^ 2 := by positivity
  have h2 : ((((N * a + r : ℤ) : ℝ)) ^ 2 + (((N * m + q : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
    (Real.rpow_pos_of_pos hpos σ).ne'
  field_simp

/-- the block kernel at modulus N: evenKernel in y (shift q/N), oddKernel in x (shift r/N), both scaled by N². -/
noncomputable def blkKN (N : ℤ) (r q : ℤ) (t : ℝ) : ℂ :=
  ((evenKernel ((((q : ℝ) / N : ℝ)) : UnitAddCircle) ((N : ℝ) ^ 2 * t) *
    oddKernel ((((r : ℝ) / N : ℝ)) : UnitAddCircle) ((N : ℝ) ^ 2 * t) : ℝ) : ℂ)

theorem blkN_mellin (N : ℤ) (hN : 0 < N) (hNe : N % 2 = 0) (r q : ℤ) (hr : r % 2 = 1) {s : ℂ}
    (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / (N : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((N * mn.2 + r : ℤ) : ℝ) : ℂ) /
          (((((N * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((N * mn.1 + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (blkKN N r q) s) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + (r : ℝ) / N : ℝ) : ℂ)‖ /
      (Real.pi * ((N : ℝ) ^ 2 * ((mn.1 : ℝ) + (q : ℝ) / N) ^ 2 +
        (N : ℝ) ^ 2 * ((mn.2 : ℝ) + (r : ℝ) / N) ^ 2)) ^ s.re := by
    have := ((blkN_summable N hN hs r q).mul_left (Real.pi ^ (-s.re) / N))
    refine this.congr fun mn => ?_
    rw [blkN_norm_term N hN hNe _ _ _ _ hr]
  have h := theta_product_mellinS ((q : ℝ) / N) ((r : ℝ) / N) ((N : ℝ) ^ 2) ((N : ℝ) ^ 2) (by positivity)
    (by positivity) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((N * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((N * mn.1 + q : ℤ) : ℝ)) ^ 2 := by
    have : ((N * mn.2 + r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast odd_lin_ne N mn.2 r hNe hr
    positivity
  have key := blkN_term_scale N hN (((N * mn.2 + r : ℤ) : ℝ)) (((N * mn.1 + q : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + (r : ℝ) / N) = ((N * mn.2 + r : ℤ) : ℝ) / N := by push_cast; field_simp
  have e2 : Real.pi * ((N : ℝ) ^ 2 * ((mn.1 : ℝ) + (q : ℝ) / N) ^ 2 +
      (N : ℝ) ^ 2 * (((N * mn.2 + r : ℤ) : ℝ) / N) ^ 2) =
      Real.pi * ((N : ℝ) ^ 2 * (((N * mn.1 + q : ℤ) : ℝ) / N) ^ 2 +
        (N : ℝ) ^ 2 * (((N * mn.2 + r : ℤ) : ℝ) / N) ^ 2) := by
    push_cast; field_simp
  rw [e1, e2, mul_div_assoc]

end FamHB

#print axioms latn_fiber
#print axioms lseries_latn
#print axioms blkN_mellin
