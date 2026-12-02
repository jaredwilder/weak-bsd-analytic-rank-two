import FormalConjectures.WeakBSDPriv.E32Close
/-! GAP A piece 4: the Mellin identity for EVERY mod-20 shifted coset of the Gaussian lattice
(x, y) = (20n + q, 20m + p): Mellin(evenKernel(p/20)·oddKernel(q/20)) = Γ(s)(1/20)(π/400)^{-s} Σ x/(x²+y²)^s.
These are E5's 50 twisted cosets (q odd, so x ≠ 0). -/

open HurwitzZeta

theorem lattice20_summable {σ : ℝ} (hσ : 3 / 2 < σ) (q p : ℤ) :
    Summable fun mn : ℤ × ℤ => |((20 * mn.2 + q : ℤ) : ℝ)| /
      ((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![20 * mn.2 + q, 20 * mn.1 + p]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

theorem term_scale20 (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / 20 : ℝ) : ℂ) / ((Real.pi * ((y / 20) ^ 2 + (x / 20) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 20 : ℂ) * ((Real.pi / 400 : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi / 400 := by positivity
  have hrw : Real.pi * ((y / 20) ^ 2 + (x / 20) ^ 2) = (Real.pi / 400) * (x ^ 2 + y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi / 400 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

theorem lat20_mellin (q p : ℤ) (hq : q % 2 = 1) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi / 400 : ℝ) : ℂ) ^ (-s) *
        ((((20 * mn.2 + q : ℤ) : ℝ) : ℂ) /
          (((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((evenKernel (((p : ℝ) / 20 : ℝ) : UnitAddCircle) t *
        oddKernel (((q : ℝ) / 20 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  have hpi : 0 < Real.pi / 400 := by positivity
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + (q : ℝ) / 20 : ℝ) : ℂ)‖ /
      (Real.pi * (((mn.1 : ℝ) + (p : ℝ) / 20) ^ 2 + ((mn.2 : ℝ) + (q : ℝ) / 20) ^ 2)) ^ s.re := by
    have := ((lattice20_summable hs q p).mul_left ((Real.pi / 400) ^ (-s.re) / 20))
    refine this.congr fun mn => ?_
    have hrw : Real.pi * (((mn.1 : ℝ) + (p : ℝ) / 20) ^ 2 + ((mn.2 : ℝ) + (q : ℝ) / 20) ^ 2) =
        (Real.pi / 400) * ((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2) := by
      push_cast; ring
    have habs : ‖(((mn.2 : ℝ) + (q : ℝ) / 20 : ℝ) : ℂ)‖ = |((20 * mn.2 + q : ℤ) : ℝ)| / 20 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; push_cast
      rw [show (mn.2 : ℝ) + (q : ℝ) / 20 = (20 * mn.2 + q) / 20 by ring, abs_div]; norm_num
    have hq0 : 0 < (((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2 := by
      have : ((20 * mn.2 + q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (20 * mn.2 + q : ℤ) ≠ 0 by omega)
      positivity
    rw [hrw, habs, Real.mul_rpow hpi.le hq0.le, Real.rpow_neg hpi.le]
    have h1 : (Real.pi / 400) ^ s.re ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
    have h2 : ((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2) ^ s.re ≠ 0 :=
      (Real.rpow_pos_of_pos hq0 _).ne'
    field_simp
  have h := theta_product_mellin ((p : ℝ) / 20) ((q : ℝ) / 20) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2 := by
    have : ((20 * mn.2 + q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (20 * mn.2 + q : ℤ) ≠ 0 by omega)
    positivity
  have key := term_scale20 (((20 * mn.2 + q : ℤ) : ℝ)) (((20 * mn.1 + p : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + (q : ℝ) / 20) = ((20 * mn.2 + q : ℤ) : ℝ) / 20 := by push_cast; ring
  have e2 : Real.pi * (((mn.1 : ℝ) + (p : ℝ) / 20) ^ 2 + (((20 * mn.2 + q : ℤ) : ℝ) / 20) ^ 2) =
      Real.pi * ((((20 * mn.1 + p : ℤ) : ℝ) / 20) ^ 2 + (((20 * mn.2 + q : ℤ) : ℝ) / 20) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]



/-! GAP A piece 5: the χ₅-twisted normalized lattice series, split into the 50 mod-20 residue cosets, sums to
the χ₅-weighted Mellin combination (= Λ_E5 / K). -/

noncomputable def χ5c (n : ℤ) : ℂ :=
  if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1

theorem χ5c_congr {a b : ℤ} (h : a % 5 = b % 5) : χ5c a = χ5c b := by
  unfold χ5c; rw [h]

noncomputable def latF5 (s : ℂ) (ab : ℤ × ℤ) : ℂ := χ5c (ab.1 ^ 2 + ab.2 ^ 2) * latF s ab

noncomputable def K20 (s : ℂ) : ℂ := Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi / 400 : ℝ) : ℂ) ^ (-s))

theorem K20_ne {s : ℂ} (hs : 3 / 2 < s.re) : K20 s ≠ 0 := by
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  refine mul_ne_zero hΓ (mul_ne_zero (by norm_num) ?_)
  rw [Ne, Complex.cpow_eq_zero_iff]; intro h
  exact absurd h.1 (Complex.ofReal_ne_zero.2 (by positivity))

noncomputable def M20 (p q : ℤ) (s : ℂ) : ℂ :=
  mellin (fun t => ((evenKernel (((p : ℝ) / 20 : ℝ) : UnitAddCircle) t *
    oddKernel (((q : ℝ) / 20 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s

/-- one residue piece of a coset (X, Y) = (4N + r, 4M + t): the subfamily M ≡ j, N ≡ l (mod 5). -/
theorem piece_hasSum (r t : ℤ) (hr : r % 4 = 1 ∨ r % 4 = 3) (ht : t % 2 = 0) (hn : (r + t) % 4 = 1)
    (j l : ℤ) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun MN : ℤ × ℤ => if MN.1 % 5 = j % 5 ∧ MN.2 % 5 = l % 5 then latF5 s (4 * MN.2 + r, 4 * MN.1 + t) else 0)
      (χ5c ((4 * l + r) ^ 2 + (4 * j + t) ^ 2) * (M20 (4 * j + t) (4 * l + r) s / K20 s)) := by
  have hK := K20_ne hs
  have hq : (4 * l + r) % 2 = 1 := by omega
  have H := (lat20_mellin (4 * l + r) (4 * j + t) hq hs).div_const (K20 s) |>.mul_left (χ5c ((4 * l + r) ^ 2 + (4 * j + t) ^ 2))
  let φ : ℤ × ℤ → ℤ × ℤ := fun mn => (5 * mn.1 + j, 5 * mn.2 + l)
  have hφ : Function.Injective φ := by
    intro a b h; simp only [φ, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  rw [← hφ.hasSum_iff]
  · refine H.congr_fun ?_
    intro mn
    simp only [φ, Function.comp]
    rw [if_pos (by constructor <;> omega)]
    unfold latF5 latF
    rw [if_pos (by unfold Normd; omega)]
    have hc : χ5c ((4 * (5 * mn.2 + l) + r) ^ 2 + (4 * (5 * mn.1 + j) + t) ^ 2) =
        χ5c ((4 * l + r) ^ 2 + (4 * j + t) ^ 2) := χ5c_congr (by
          have e1 : (4 * (5 * mn.2 + l) + r) = (4 * l + r) + 5 * (4 * mn.2) := by ring
          have e2 : (4 * (5 * mn.1 + j) + t) = (4 * j + t) + 5 * (4 * mn.1) := by ring
          rw [e1, e2]; ring_nf; omega)
    rw [hc]
    have hK' : Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi / 400 : ℝ) : ℂ) ^ (-s)) ≠ 0 := hK
    unfold K20
    congr 1
    rw [eq_div_iff hK']
    push_cast
    ring_nf
  · intro MN hMN
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hMN
    exact ⟨((MN.1 - j) / 5, (MN.2 - l) / 5), by simp only [φ]; exact Prod.ext (by omega) (by omega)⟩



/-! GAP A piece 6: whole cosets, then the whole twisted lattice series. -/

theorem coset_hasSum (r t : ℤ) (hr : r % 4 = 1 ∨ r % 4 = 3) (ht : t % 2 = 0) (hn : (r + t) % 4 = 1)
    {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun MN : ℤ × ℤ => latF5 s (4 * MN.2 + r, 4 * MN.1 + t))
      (∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
        χ5c ((4 * (l : ℤ) + r) ^ 2 + (4 * (j : ℤ) + t) ^ 2) * (M20 (4 * (j : ℤ) + t) (4 * (l : ℤ) + r) s / K20 s)) := by
  have H := hasSum_sum (fun j (_ : j ∈ Finset.range 5) =>
    hasSum_sum (fun l (_ : l ∈ Finset.range 5) => piece_hasSum r t hr ht hn (j : ℤ) (l : ℤ) hs))
  refine H.congr_fun ?_
  intro MN
  have hj : (MN.1 % 5).toNat ∈ Finset.range 5 := by simp; omega
  have hl : (MN.2 % 5).toNat ∈ Finset.range 5 := by simp; omega
  rw [Finset.sum_eq_single (MN.1 % 5).toNat, Finset.sum_eq_single (MN.2 % 5).toNat]
  · rw [if_pos (by constructor <;> omega)]
  · intro l hl5 hl'; have := Finset.mem_range.1 hl5; rw [if_neg (by omega)]
  · intro h; exact absurd hl h
  · intro j hj5 hj'
    have := Finset.mem_range.1 hj5
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [if_neg (by omega)]
  · intro h; exact absurd hj h

noncomputable def lat5Val (s : ℂ) : ℂ :=
  (∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
      χ5c ((4 * (l : ℤ) + 1) ^ 2 + (4 * (j : ℤ) + 0) ^ 2) * (M20 (4 * (j : ℤ) + 0) (4 * (l : ℤ) + 1) s / K20 s)) +
  (∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
      χ5c ((4 * (l : ℤ) + -1) ^ 2 + (4 * (j : ℤ) + 2) ^ 2) * (M20 (4 * (j : ℤ) + 2) (4 * (l : ℤ) + -1) s / K20 s))

theorem latF5_zero_off (s : ℂ) (ab : ℤ × ℤ) (h : ab ∉ Set.range latEmb) : latF5 s ab = 0 := by
  unfold latF5; rw [latF_zero_off s ab h, mul_zero]

/-- THE TWISTED LATTICE SERIES, assembled: Σ over Normd α of χ₅(Nα)·Re α / Nα^s = lat5Val s. -/
theorem latF5_hasSum {s : ℂ} (hs : 3 / 2 < s.re) : HasSum (latF5 s) (lat5Val s) := by
  have hA := coset_hasSum 1 0 (Or.inl rfl) rfl rfl hs
  have hB := coset_hasSum (-1) 2 (Or.inr rfl) rfl rfl hs
  have h : HasSum (Sum.elim (fun mn : ℤ × ℤ => latF5 s (4 * mn.2 + 1, 4 * mn.1 + 0))
      (fun mn : ℤ × ℤ => latF5 s (4 * mn.2 + -1, 4 * mn.1 + 2))) (lat5Val s) := HasSum.sum hA hB
  rw [← latEmb_injective.hasSum_iff (latF5_zero_off s)]
  convert h using 1
  funext i
  rcases i with mn | mn <;> simp [latEmb] <;> ring_nf



/-! GAP A piece 7: the twisted hB. Λ_E5 (50 cmFEPair Λ's) times 20·e^{cs}/Γ(s), c = log(π/400), is the
χ₅-twisted Hecke L-series Σ χ₅(n)·hc(n)·n^{-s} on Re s > 3/2. -/

noncomputable def LambdaE5 (s : ℂ) : ℂ :=
  (∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
      χ5c ((4 * (l : ℤ) + 1) ^ 2 + (4 * (j : ℤ) + 0) ^ 2) *
        (cmFEPair ((((4 * (j : ℤ) + 0 : ℤ) : ℝ) / 20 : ℝ) : UnitAddCircle)
          ((((4 * (l : ℤ) + 1 : ℤ) : ℝ) / 20 : ℝ) : UnitAddCircle)).Λ s) +
  (∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
      χ5c ((4 * (l : ℤ) + -1) ^ 2 + (4 * (j : ℤ) + 2) ^ 2) *
        (cmFEPair ((((4 * (j : ℤ) + 2 : ℤ) : ℝ) / 20 : ℝ) : UnitAddCircle)
          ((((4 * (l : ℤ) + -1 : ℤ) : ℝ) / 20 : ℝ) : UnitAddCircle)).Λ s)

theorem LambdaE5_differentiable : Differentiable ℂ LambdaE5 := by
  have h : ∀ a b : UnitAddCircle, Differentiable ℂ (cmFEPair a b).Λ := fun a b s => cmFEPair_differentiable a b s
  unfold LambdaE5
  fun_prop

theorem cmΛ (a b : UnitAddCircle) (s : ℂ) : (cmFEPair a b).Λ s = mellin (cmFEPair a b).f s :=
  WeakFEPair.Λ_eq_mellin_of_zero (cmFEPair a b) rfl rfl s

theorem LambdaE5_eq {s : ℂ} (hs : 3 / 2 < s.re) : LambdaE5 s = K20 s * lat5Val s := by
  have hK := K20_ne hs
  unfold LambdaE5 lat5Val
  simp only [cmΛ]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl (fun j _ => ?_) <;> rw [Finset.mul_sum] <;>
    refine Finset.sum_congr rfl (fun l _ => ?_) <;> unfold M20 <;> field_simp <;> rfl

theorem fiber_tsum5 (s : ℂ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), latF5 s b = LSeries.term (fun m => χ5c m * (hc m : ℂ)) s n := by
  have hfib : ∀ b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), latF5 s b = χ5c (n : ℤ) * latF s b := by
    rintro ⟨b, hb⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hb
    unfold latF5; rw [latN_eq.mp hb]
  rw [tsum_congr hfib, tsum_mul_left, fiber_tsum]
  rw [LSeries.term_def, LSeries.term_def]
  split_ifs <;> simp [mul_div_assoc]

theorem lseries_twist_eq {s : ℂ} (hs : Summable (latF5 s)) :
    LSeries (fun m => χ5c m * (hc m : ℂ)) s = ∑' ab, latF5 s ab := by
  have h := hs.hasSum.tsum_fiberwise latN
  simp only [fiber_tsum5] at h
  exact h.tsum_eq

/-- THE TWISTED ANALYTIC WALL, PROVED. -/
theorem E5_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    LambdaE5 s * (20 * Gnorm (Complex.log ((Real.pi / 400 : ℝ) : ℂ)) s) =
      LSeries (fun m => χ5c m * (hc m : ℂ)) s := by
  have H := latF5_hasSum hs
  rw [lseries_twist_eq H.summable, H.tsum_eq, LambdaE5_eq hs]
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hq : ((Real.pi / 400 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hexp : Complex.exp (Complex.log ((Real.pi / 400 : ℝ) : ℂ) * s) = ((Real.pi / 400 : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  have hps : ((Real.pi / 400 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  unfold Gnorm K20
  rw [hexp, Complex.cpow_neg]
  field_simp

#print axioms E5_hB
