import Mathlib
/-! mod32 shot 1: f32 = η(4z)²η(8z)². T-law, Fricke law, and the 12th power is weight-24 modular for all of
Γ0(8) (hence Γ0(32)), via Mathlib's level-one Δ = η^24. -/

open Complex ModularForm MatrixGroups
open UpperHalfPlane hiding I
open scoped Real

noncomputable def f32 (z : ℂ) : ℂ := η (4 * z) ^ 2 * η (8 * z) ^ 2

/-- η^24 is weight-12 invariant under every SL(2,ℤ) element (Mathlib Δ, S + T generators). -/
theorem eta24_SL (A : SL(2, ℤ)) (τ : ℍ) :
    η ((A • τ : ℍ) : ℂ) ^ 24 = denom (A : GL (Fin 2) ℝ) τ ^ 12 * η (τ : ℂ) ^ 24 := by
  have h := congr_fun (SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant
    discriminant_T_invariant A) τ
  rw [SL_slash_apply] at h
  have hd : denom (A : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  simp only [discriminant] at h
  rw [← h, zpow_neg, show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast]
  field_simp

/-- Integer-entry form: ad - bc = 1, Im z > 0. -/
theorem eta24_mat (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    η ((a * z + b) / (c * z + d)) ^ 24 = (c * z + d) ^ 12 * η z ^ 24 := by
  let A : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two_of]; linarith⟩
  have h := eta24_SL A ⟨z, hz⟩
  have hc := coe_specialLinearGroup_apply A ⟨z, hz⟩
  rw [hc] at h
  have e10 : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A : Matrix (Fin 2) (Fin 2) ℝ) 1 0)
      = (c : ℝ) := by
    first
    | rfl
    | simp [A, Matrix.SpecialLinearGroup.map]
  have e11 : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A : Matrix (Fin 2) (Fin 2) ℝ) 1 1)
      = (d : ℝ) := by
    first
    | rfl
    | simp [A, Matrix.SpecialLinearGroup.map]
  simp only [denom, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.toGL]
    at h
  simp [A] at h
  rw [e10, e11] at h
  simpa using h

theorem f32_T (z : ℂ) : f32 (z + 1) = f32 z := by
  have e : ∀ m : ℕ, η (m * (z + 1)) = cexp (2 * π * I * m / 24) * η (m * z) := by
    intro m
    have hq1 : Function.Periodic.qParam 1 (m * (z + 1)) = Function.Periodic.qParam 1 (m * z) := by
      simp only [Function.Periodic.qParam]
      rw [show 2 * π * I * (↑m * (z + 1)) / ((1 : ℝ) : ℂ) = 2 * π * I * (↑m * z) / ((1 : ℝ) : ℂ)
        + m * (2 * π * I) by push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have hq24 : Function.Periodic.qParam 24 (m * (z + 1)) =
        cexp (2 * π * I * m / 24) * Function.Periodic.qParam 24 (m * z) := by
      simp only [Function.Periodic.qParam]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [ModularForm.eta, ModularForm.eta_q, hq1, hq24]
    ring
  have e4 := e 4
  have e8 := e 8
  push_cast at e4 e8
  unfold f32
  have hone : cexp (2 * π * I * 4 / 24) ^ 2 * cexp (2 * π * I * 8 / 24) ^ 2 = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show ((2:ℕ) : ℂ) * (2 * π * I * 4 / 24) + ((2:ℕ) : ℂ) * (2 * π * I * 8 / 24)
      = ((1:ℕ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact Complex.exp_nat_mul_two_pi_mul_I 1
  rw [e4, e8]
  calc _ = (cexp (2 * π * I * 4 / 24) ^ 2 * cexp (2 * π * I * 8 / 24) ^ 2) *
      (η (4 * z) ^ 2 * η (8 * z) ^ 2) := by ring
    _ = _ := by rw [hone, one_mul]

/-- f32's 12th power transforms with weight 24 under every γ ∈ Γ0(8) (8 ∣ c), in particular Γ0(32). -/
theorem f32_pow12_Gamma0_8 (a b c d : ℤ) (hdet : a * d - b * c = 1) (h8 : 8 ∣ c) (z : ℂ)
    (hz : 0 < z.im) :
    f32 ((a * z + b) / (c * z + d)) ^ 12 = (c * z + d) ^ 24 * f32 z ^ 12 := by
  obtain ⟨k, rfl⟩ := h8
  have hden : ((8 * k : ℤ) : ℂ) * z + d ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    rcases this with h | h
    · simp_all
    · linarith
  have h4z : 0 < (4 * z).im := by simp; linarith
  have h8z : 0 < (8 * z).im := by simp; linarith
  have A4 := eta24_mat a (4 * b) (2 * k) d (by linarith) (4 * z) h4z
  have A8 := eta24_mat a (8 * b) k d (by linarith) (8 * z) h8z
  have k4 : (4 : ℂ) * ((a * z + b) / (((8 * k : ℤ) : ℂ) * z + d)) =
      (a * (4 * z) + ((4 * b : ℤ) : ℂ)) / (((2 * k : ℤ) : ℂ) * (4 * z) + d) := by
    push_cast at hden ⊢
    rw [show (2 * (k : ℂ)) * (4 * z) + d = 8 * k * z + d by ring]
    field_simp
  have k8 : (8 : ℂ) * ((a * z + b) / (((8 * k : ℤ) : ℂ) * z + d)) =
      (a * (8 * z) + ((8 * b : ℤ) : ℂ)) / ((k : ℂ) * (8 * z) + d) := by
    push_cast at hden ⊢
    rw [show (k : ℂ) * (8 * z) + d = 8 * k * z + d by ring]
    field_simp
  unfold f32
  rw [k4, k8]
  have p : ∀ x y : ℂ, (x ^ 2 * y ^ 2) ^ 12 = x ^ 24 * y ^ 24 := fun x y => by ring
  rw [p, p, A4, A8]
  push_cast
  ring

theorem csqrt_sq' {w : ℂ} (hw : w ≠ 0) : sqrt w ^ 2 = w := by
  rw [sqrt_eq_exp hw, ← exp_nat_mul]
  push_cast
  ring_nf
  exact exp_log hw

/-- η(-1/u)² = -i u η(u)² on the upper half-plane (Mathlib eta S-law, squared). -/
theorem eta_neg_inv_sq (u : ℂ) (hu : 0 < u.im) : η (-1 / u) ^ 2 = -I * u * η u ^ 2 := by
  have hmem : u ∈ upperHalfPlaneSet := hu
  have h := eta_comp_eq_csqrt_I_inv hmem
  have h' : η (-1 / u) = (sqrt I)⁻¹ * (sqrt u * η u) := by simpa using h
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  rw [h', mul_pow, mul_pow, inv_pow, csqrt_sq' I_ne_zero, csqrt_sq' hu0, Complex.inv_I]
  ring

/-- Fricke W32: f32(-1/(32 z)) = -32 z² f32(z). -/
theorem f32_fricke (z : ℂ) (hz : 0 < z.im) : f32 (-1 / (32 * z)) = -32 * z ^ 2 * f32 z := by
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  have h1 : 4 * (-1 / (32 * z)) = -1 / (8 * z) := by field_simp; ring
  have h2 : 8 * (-1 / (32 * z)) = -1 / (4 * z) := by field_simp; ring
  have h8 : 0 < (8 * z).im := by simp; linarith
  have h4 : 0 < (4 * z).im := by simp; linarith
  unfold f32
  rw [h1, h2, eta_neg_inv_sq _ h8, eta_neg_inv_sq _ h4]
  linear_combination (32 * z ^ 2 * η (4 * z) ^ 2 * η (8 * z) ^ 2) * Complex.I_sq

/-- The non-trivial generator [[1,0],[32,1]] of Γ0(32): f32(z/(32z+1)) = (32z+1)² f32(z).
(It is W32 · T⁻¹ · W32⁻¹; proved from f32_fricke and f32_T.) -/
theorem f32_gen32 (z : ℂ) (hz : 0 < z.im) : f32 (z / (32 * z + 1)) = (32 * z + 1) ^ 2 * f32 z := by
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  have hW : (32 * z + 1) ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0
    simp at this
    linarith
  set u := z / (32 * z + 1) with hu_def
  have hui : 0 < u.im := by
    have : u.im = z.im / Complex.normSq (32 * z + 1) := by
      rw [hu_def, Complex.div_im]
      simp
      ring
    rw [this]
    exact div_pos hz (Complex.normSq_pos.mpr hW)
  have hshift : -1 / (32 * u) = -1 / (32 * z) - 1 := by
    rw [hu_def]
    field_simp
    ring
  have key : -32 * u ^ 2 * f32 u = -32 * z ^ 2 * f32 z := by
    rw [← f32_fricke u hui, hshift, ← f32_fricke z hz]
    have := f32_T (-1 / (32 * z) - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  have hu2 : u ^ 2 * (32 * z + 1) ^ 2 = z ^ 2 := by
    rw [hu_def, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hW)]
  apply mul_left_cancel₀ (pow_ne_zero 2 hz0)
  linear_combination (-(f32 u)) * hu2 + ((32 * z + 1) ^ 2 / (-32)) * key

theorem f32_ne_zero (z : ℂ) (hz : 0 < z.im) : f32 z ≠ 0 := by
  have h4 : (4 * z) ∈ upperHalfPlaneSet := by show 0 < (4 * z).im; simp; linarith
  have h8 : (8 * z) ∈ upperHalfPlaneSet := by show 0 < (8 * z).im; simp; linarith
  unfold f32
  exact mul_ne_zero (pow_ne_zero 2 (eta_ne_zero h4)) (pow_ne_zero 2 (eta_ne_zero h8))


/-! ## /solve step 18: attack on the open lemma `f32_Gamma0_32`, step 1 of its named plan:
the 12th-root-of-unity factor ζ(γ) is a CONSTANT (continuity on the connected upper half-plane). -/

theorem f32_contAt (w : ℂ) (hw : 0 < w.im) : ContinuousAt f32 w := by
  have h4 : (4 * w) ∈ upperHalfPlaneSet := by show 0 < (4 * w).im; simp; linarith
  have h8 : (8 * w) ∈ upperHalfPlaneSet := by show 0 < (8 * w).im; simp; linarith
  have c4 : ContinuousAt (fun z : ℂ => η (4 * z)) w :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet h4).continuousAt.comp (by fun_prop)
  have c8 : ContinuousAt (fun z : ℂ => η (8 * z)) w :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet h8).continuousAt.comp (by fun_prop)
  unfold f32
  exact (c4.pow 2).mul (c8.pow 2)

theorem den_ne (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    (c : ℂ) * z + d ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  rcases him with hc | hz0
  · subst hc
    have hre := congrArg Complex.re h
    simp at hre
    subst hre
    simp at hdet
  · linarith

theorem mob_im_pos (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    0 < ((a * z + b) / (c * z + d)).im := by
  have hden := den_ne a b c d hdet z hz
  rw [Complex.div_im]
  have hn : 0 < Complex.normSq ((c : ℂ) * z + d) := Complex.normSq_pos.mpr hden
  have key : (((a : ℂ) * z + b).im * ((c : ℂ) * z + d).re - ((a : ℂ) * z + b).re * ((c : ℂ) * z + d).im)
      = z.im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.add_re,
      Complex.mul_re]
    have hd' : ((a : ℝ) * d - b * c) = 1 := by exact_mod_cast hdet
    linear_combination z.im * hd'
  have : ((a : ℂ) * z + b).im * ((c : ℂ) * z + d).re / Complex.normSq ((c : ℂ) * z + d) -
      ((a : ℂ) * z + b).re * ((c : ℂ) * z + d).im / Complex.normSq ((c : ℂ) * z + d) =
      z.im / Complex.normSq ((c : ℂ) * z + d) := by
    rw [← key]; ring
  rw [this]
  exact div_pos hz hn


/-- the candidate character: z ↦ f32(γz) / ((cz+d)² f32 z) -/
noncomputable def zg (a b c d : ℤ) (z : ℂ) : ℂ :=
  f32 ((a * z + b) / (c * z + d)) / (((c : ℂ) * z + d) ^ 2 * f32 z)

theorem zg_contAt (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    ContinuousAt (zg a b c d) z := by
  have hm : ContinuousAt (fun z : ℂ => ((a : ℂ) * z + b) / ((c : ℂ) * z + d)) z :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (den_ne a b c d hdet z hz)
  have hf : ContinuousAt (fun z : ℂ => f32 (((a : ℂ) * z + b) / ((c : ℂ) * z + d))) z :=
    ContinuousAt.comp (g := f32) (f := fun z : ℂ => ((a : ℂ) * z + b) / ((c : ℂ) * z + d))
      (f32_contAt _ (mob_im_pos a b c d hdet z hz)) hm
  have hq : ContinuousAt (fun z : ℂ => ((c : ℂ) * z + d) ^ 2 * f32 z) z :=
    (by fun_prop : ContinuousAt (fun z : ℂ => ((c : ℂ) * z + d) ^ 2) z).mul (f32_contAt z hz)
  have hne : ((c : ℂ) * z + d) ^ 2 * f32 z ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (den_ne a b c d hdet z hz)) (f32_ne_zero z hz)
  exact hf.div hq hne

theorem zg_pow12 (a b c d : ℤ) (hdet : a * d - b * c = 1) (h8 : 8 ∣ c) (z : ℂ) (hz : 0 < z.im) :
    zg a b c d z ^ 12 = 1 := by
  unfold zg
  rw [div_pow, mul_pow, ← pow_mul, f32_pow12_Gamma0_8 a b c d hdet h8 z hz]
  exact div_self (mul_ne_zero (pow_ne_zero _ (den_ne a b c d hdet z hz))
    (pow_ne_zero _ (f32_ne_zero z hz)))

/-- **ζ(γ) is a constant 12th root of unity** for every γ ∈ Γ0(8). -/
theorem f32_zeta_const (a b c d : ℤ) (hdet : a * d - b * c = 1) (h8 : 8 ∣ c) :
    ∃ ζ : ℂ, ζ ^ 12 = 1 ∧ ∀ z : ℂ, 0 < z.im →
      f32 ((a * z + b) / (c * z + d)) = ζ * ((c * z + d) ^ 2 * f32 z) := by
  have hconn : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hTfin : ({w : ℂ | w ^ 12 = 1} : Set ℂ).Finite := by
    refine (Polynomial.nthRoots 12 (1 : ℂ)).toFinset.finite_toSet.subset ?_
    intro w hw
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_nthRoots (by norm_num)).mpr hw
  have hdisc : IsDiscrete ({w : ℂ | w ^ 12 = 1} : Set ℂ) := by
    rw [isDiscrete_iff_discreteTopology]
    haveI : Finite ({w : ℂ | w ^ 12 = 1} : Set ℂ) := hTfin.to_subtype
    infer_instance
  have hcont : ContinuousOn (zg a b c d) {z : ℂ | 0 < z.im} := fun z hz =>
    (zg_contAt a b c d hdet z hz).continuousWithinAt
  have hmaps : Set.MapsTo (zg a b c d) {z : ℂ | 0 < z.im} {w : ℂ | w ^ 12 = 1} :=
    fun z hz => zg_pow12 a b c d hdet h8 z hz
  have hI : (I : ℂ) ∈ {z : ℂ | 0 < z.im} := by show 0 < I.im; simp
  refine ⟨zg a b c d I, zg_pow12 a b c d hdet h8 I (by simp), fun z hz => ?_⟩
  have hconst : zg a b c d z = zg a b c d I := hconn.constant_of_mapsTo hdisc hcont hmaps hz hI
  rw [← hconst]
  unfold zg
  rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 (den_ne a b c d hdet z hz)) (f32_ne_zero z hz))]

#print axioms f32_zeta_const

/-- **ζ(γ) = 1 from ONE point**: if the weight-2 law holds at a single z0 in ℍ, it holds on all of ℍ
(f32_zeta_const). Reduces the open lemma to one exact evaluation per generator. -/
theorem f32_law_of_one_point (a b c d : ℤ) (hdet : a * d - b * c = 1) (h8 : 8 ∣ c) (z0 : ℂ)
    (hz0 : 0 < z0.im) (h0 : f32 ((a * z0 + b) / (c * z0 + d)) = (c * z0 + d) ^ 2 * f32 z0)
    (z : ℂ) (hz : 0 < z.im) :
    f32 ((a * z + b) / (c * z + d)) = (c * z + d) ^ 2 * f32 z := by
  obtain ⟨ζ, -, hζ⟩ := f32_zeta_const a b c d hdet h8
  have hne : ((c : ℂ) * z0 + d) ^ 2 * f32 z0 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (den_ne a b c d hdet z0 hz0)) (f32_ne_zero z0 hz0)
  have hζ1 : ζ = 1 := by
    have := hζ z0 hz0
    rw [h0] at this
    have h2 : (1 - ζ) * (((c : ℂ) * z0 + d) ^ 2 * f32 z0) = 0 := by linear_combination this
    have := (mul_eq_zero.mp h2).resolve_right hne
    linear_combination -this
  rw [hζ z hz, hζ1, one_mul]

/-! ## KBK r1: the quarter-translation symmetry of f32 (normaliser of Γ0(32)), toward ζ = 1. -/

theorem eta_add_nat (w : ℂ) (k : ℕ) : η (w + k) = cexp (2 * π * I * k / 24) * η w := by
  have hq1 : Function.Periodic.qParam 1 (w + k) = Function.Periodic.qParam 1 w := by
    simp only [Function.Periodic.qParam]
    rw [show 2 * π * I * (w + k) / ((1 : ℝ) : ℂ) = 2 * π * I * w / ((1 : ℝ) : ℂ)
      + k * (2 * π * I) by push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hq24 : Function.Periodic.qParam 24 (w + k) =
      cexp (2 * π * I * k / 24) * Function.Periodic.qParam 24 w := by
    simp only [Function.Periodic.qParam]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, ModularForm.eta_q, hq1, hq24]
  ring

/-- **f32(z + 1/4) = i·f32(z)** (q-expansion supported on n ≡ 1 mod 4). -/
theorem f32_quarter (z : ℂ) : f32 (z + 1 / 4) = I * f32 z := by
  have e4 : η (4 * (z + 1 / 4)) = cexp (2 * π * I * ((1 : ℕ) : ℂ) / 24) * η (4 * z) := by
    rw [show 4 * (z + 1 / 4) = 4 * z + ((1 : ℕ) : ℂ) by push_cast; ring]
    exact eta_add_nat _ 1
  have e8 : η (8 * (z + 1 / 4)) = cexp (2 * π * I * ((2 : ℕ) : ℂ) / 24) * η (8 * z) := by
    rw [show 8 * (z + 1 / 4) = 8 * z + ((2 : ℕ) : ℂ) by push_cast; ring]
    exact eta_add_nat _ 2
  have hI : cexp (2 * π * I * ((1 : ℕ) : ℂ) / 24) ^ 2 * cexp (2 * π * I * ((2 : ℕ) : ℂ) / 24) ^ 2 = I := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show ((2 : ℕ) : ℂ) * (2 * π * I * ((1 : ℕ) : ℂ) / 24) + ((2 : ℕ) : ℂ) * (2 * π * I * ((2 : ℕ) : ℂ) / 24)
      = (π / 2 : ℂ) * I by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  unfold f32
  rw [e4, e8]
  calc _ = (cexp (2 * π * I * ((1 : ℕ) : ℂ) / 24) ^ 2 * cexp (2 * π * I * ((2 : ℕ) : ℂ) / 24) ^ 2) *
      (η (4 * z) ^ 2 * η (8 * z) ^ 2) := by ring
    _ = _ := by rw [hI]

/-! ## zeta1: the full Γ0(32) law, via g2(z) = η(z)²η(2z)² on Γ0(2) with the explicit character
χ([[a,b],[2h,d]]) = i^(a(b-h)), proved by Euclid descent on (h, d) with T^{±1}, L^{±1}. -/

noncomputable def g2 (z : ℂ) : ℂ := η z ^ 2 * η (2 * z) ^ 2

theorem f32_eq_g2 (z : ℂ) : f32 z = g2 (4 * z) := by
  unfold f32 g2
  rw [show 2 * (4 * z) = 8 * z by ring]

theorem g2_T (w : ℂ) : g2 (w + 1) = I * g2 w := by
  have h := f32_quarter (w / 4)
  rw [f32_eq_g2, f32_eq_g2, show 4 * (w / 4 + 1 / 4) = w + 1 by ring,
    show 4 * (w / 4) = w by ring] at h
  exact h

theorem g2_Tinv (w : ℂ) : g2 (w - 1) = -I * g2 w := by
  have h := g2_T (w - 1)
  rw [sub_add_cancel] at h
  rw [h]
  linear_combination (g2 (w - 1)) * Complex.I_sq

theorem g2_W (z : ℂ) (hz : 0 < z.im) : g2 (-1 / (2 * z)) = -2 * z ^ 2 * g2 z := by
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  have h2 : 2 * (-1 / (2 * z)) = -1 / z := by
    field_simp
  have h2z : 0 < (2 * z).im := by simp; linarith
  unfold g2
  rw [h2, eta_neg_inv_sq _ h2z, eta_neg_inv_sq _ hz]
  linear_combination (2 * z ^ 2 * η z ^ 2 * η (2 * z) ^ 2) * Complex.I_sq

theorem g2_L (z : ℂ) (hz : 0 < z.im) : g2 (z / (2 * z + 1)) = -I * (2 * z + 1) ^ 2 * g2 z := by
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  have hW : (2 * z + 1) ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0
    simp at this
    linarith
  set u := z / (2 * z + 1) with hu_def
  have hui : 0 < u.im := by
    have : u.im = z.im / Complex.normSq (2 * z + 1) := by
      rw [hu_def, Complex.div_im]
      simp
      ring
    rw [this]
    exact div_pos hz (Complex.normSq_pos.mpr hW)
  have hshift : -1 / (2 * u) = -1 / (2 * z) - 1 := by
    rw [hu_def]
    field_simp
    ring
  have key : -2 * u ^ 2 * g2 u = -I * (-2 * z ^ 2 * g2 z) := by
    rw [← g2_W u hui, hshift, ← g2_W z hz]
    exact g2_Tinv _
  have hu2 : u ^ 2 * (2 * z + 1) ^ 2 = z ^ 2 := by
    rw [hu_def, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hW)]
  apply mul_left_cancel₀ (pow_ne_zero 2 hz0)
  linear_combination (-(g2 u)) * hu2 + ((2 * z + 1) ^ 2 / (-2)) * key

theorem g2_Linv (z : ℂ) (hz : 0 < z.im) : g2 (z / (-2 * z + 1)) = I * (-2 * z + 1) ^ 2 * g2 z := by
  have hq : (-2 * z + 1) ≠ 0 := by
    have := den_ne 1 0 (-2) 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  set w := z / (-2 * z + 1) with hw
  have hwi : 0 < w.im := by
    have := mob_im_pos 1 0 (-2) 1 (by norm_num) z hz
    push_cast at this
    simpa [hw] using this
  have hwq : w * (-2 * z + 1) = z := by
    rw [hw, div_mul_cancel₀ _ hq]
  have h2 : (2 * w + 1) * (-2 * z + 1) - 1 = 0 := by
    linear_combination 2 * hwq
  have h1 : w / (2 * w + 1) = z := by
    have hp : (2 * w + 1) ≠ 0 := by
      intro h0
      rw [h0] at h2
      simp at h2
    rw [div_eq_iff hp]
    linear_combination (-w) * h2 + (2 * w + 1) * hwq
  have hL := g2_L w hwi
  rw [h1] at hL
  linear_combination (-I * (-2 * z + 1) ^ 2) * hL - g2 w * ((2 * w + 1) * (-2 * z + 1) + 1) * h2
    + g2 w * (2 * w + 1) ^ 2 * (-2 * z + 1) ^ 2 * Complex.I_sq

theorem g2_add_int (z : ℂ) (n : ℤ) : g2 (z + n) = I ^ n * g2 z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have e : z + (((i : ℤ) + 1 : ℤ) : ℂ) = (z + ((i : ℤ) : ℂ)) + 1 := by push_cast; ring
    rw [e, g2_T, ih, zpow_add_one₀ I_ne_zero]
    ring
  | pred i ih =>
    have e : z + ((-(i : ℤ) - 1 : ℤ) : ℂ) = (z + ((-(i : ℤ) : ℤ) : ℂ)) - 1 := by push_cast; ring
    rw [e, g2_Tinv, ih, zpow_sub_one₀ I_ne_zero, Complex.inv_I]
    ring

theorem I_zpow_congr (m n : ℤ) (h : (m : ZMod 4) = (n : ZMod 4)) : (I : ℂ) ^ m = I ^ n := by
  have h0 : ((n - m : ℤ) : ZMod 4) = 0 := by push_cast; rw [h]; ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (n - m) 4).mp h0
  have hn : n = m + 4 * k := by push_cast at hk; omega
  have h4 : (I : ℂ) ^ (4 * k) = 1 := by
    rw [zpow_mul, show ((4 : ℤ)) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_pow_four, one_zpow]
  rw [hn, zpow_add₀ I_ne_zero, h4, mul_one]

theorem zc (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1) :
    (a : ZMod 4) * d - b * (2 * h) = 1 := by
  have := congrArg (Int.cast : ℤ → ZMod 4) hdet
  push_cast at this
  exact this

theorem zT_plus : ∀ a b h d : ZMod 4, a * d - b * (2 * h) = 1 → a * (b - h) = a * ((b - a) - h) + 1 := by
  decide
theorem zT_minus : ∀ a b h d : ZMod 4, a * d - b * (2 * h) = 1 → a * (b - h) = a * ((b + a) - h) - 1 := by
  decide
theorem zL_plus : ∀ a b h d : ZMod 4, a * d - b * (2 * h) = 1 →
    a * (b - h) = (a - 2 * b) * (b - (h - d)) - 1 := by
  decide
theorem zL_minus : ∀ a b h d : ZMod 4, a * d - b * (2 * h) = 1 →
    a * (b - h) = (a + 2 * b) * (b - (h + d)) + 1 := by
  decide

/-- the weight-2 law for g2 under [[a,b],[2h,d]] with character i^(a(b-h)). -/
abbrev LawG (a b h d : ℤ) : Prop := ∀ z : ℂ, 0 < z.im →
  g2 ((a * z + b) / (((2 * h : ℤ) : ℂ) * z + d)) = I ^ (a * (b - h)) * (((2 * h : ℤ) : ℂ) * z + d) ^ 2 * g2 z

theorem stepTp (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1)
    (hL : LawG a (b - a) h (d - 2 * h)) : LawG a b h d := by
  intro z hz
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have H := hL (z + 1) hz1
  have e1 : ((a : ℂ) * z + b) / (((2 * h : ℤ) : ℂ) * z + d)
      = ((a : ℂ) * (z + 1) + ((b - a : ℤ) : ℂ)) / (((2 * h : ℤ) : ℂ) * (z + 1) + ((d - 2 * h : ℤ) : ℂ)) := by
    congr 1 <;> push_cast <;> ring
  have ex : (I : ℂ) ^ (a * (b - h)) = I ^ (a * ((b - a) - h)) * I := by
    rw [← zpow_add_one₀ I_ne_zero]
    apply I_zpow_congr
    push_cast
    exact zT_plus _ _ _ _ (zc a b h d hdet)
  rw [e1, H, g2_T, ex]
  push_cast
  ring

theorem stepTm (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1)
    (hL : LawG a (b + a) h (d + 2 * h)) : LawG a b h d := by
  intro z hz
  have hz1 : 0 < (z - 1).im := by simpa using hz
  have H := hL (z - 1) hz1
  have e1 : ((a : ℂ) * z + b) / (((2 * h : ℤ) : ℂ) * z + d)
      = ((a : ℂ) * (z - 1) + ((b + a : ℤ) : ℂ)) / (((2 * h : ℤ) : ℂ) * (z - 1) + ((d + 2 * h : ℤ) : ℂ)) := by
    congr 1 <;> push_cast <;> ring
  have ex : (I : ℂ) ^ (a * (b - h)) = I ^ (a * ((b + a) - h)) * (-I) := by
    rw [← Complex.inv_I, ← zpow_sub_one₀ I_ne_zero]
    apply I_zpow_congr
    push_cast
    exact zT_minus _ _ _ _ (zc a b h d hdet)
  rw [e1, H, g2_Tinv, ex]
  push_cast
  ring

theorem stepLp (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1)
    (hL : LawG (a - 2 * b) b (h - d) d) : LawG a b h d := by
  intro z hz
  have hp : (2 * z + 1) ≠ 0 := by
    have := den_ne 1 0 2 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have hw : 0 < (z / (2 * z + 1)).im := by
    have := mob_im_pos 1 0 2 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have H := hL _ hw
  have hzp : z / (2 * z + 1) * (2 * z + 1) = z := div_mul_cancel₀ _ hp
  have hN : (((a - 2 * b : ℤ) : ℂ) * (z / (2 * z + 1)) + (b : ℂ)) * (2 * z + 1) = (a : ℂ) * z + b := by
    push_cast
    linear_combination ((a : ℂ) - 2 * b) * hzp
  have hD : (((2 * (h - d) : ℤ) : ℂ) * (z / (2 * z + 1)) + (d : ℂ)) * (2 * z + 1)
      = ((2 * h : ℤ) : ℂ) * z + d := by
    push_cast
    linear_combination (2 * ((h : ℂ) - d)) * hzp
  have e1 : ((a : ℂ) * z + b) / (((2 * h : ℤ) : ℂ) * z + d) =
      (((a - 2 * b : ℤ) : ℂ) * (z / (2 * z + 1)) + (b : ℂ)) /
      (((2 * (h - d) : ℤ) : ℂ) * (z / (2 * z + 1)) + (d : ℂ)) := by
    rw [← hN, ← hD, mul_div_mul_right _ _ hp]
  have ex : (I : ℂ) ^ (a * (b - h)) = I ^ ((a - 2 * b) * (b - (h - d))) * (-I) := by
    rw [← Complex.inv_I, ← zpow_sub_one₀ I_ne_zero]
    apply I_zpow_congr
    push_cast
    exact zL_plus _ _ _ _ (zc a b h d hdet)
  rw [e1, H, g2_L z hz, ex, ← hD]
  ring

theorem stepLm (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1)
    (hL : LawG (a + 2 * b) b (h + d) d) : LawG a b h d := by
  intro z hz
  have hp : (-2 * z + 1) ≠ 0 := by
    have := den_ne 1 0 (-2) 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have hw : 0 < (z / (-2 * z + 1)).im := by
    have := mob_im_pos 1 0 (-2) 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have H := hL _ hw
  have hzp : z / (-2 * z + 1) * (-2 * z + 1) = z := div_mul_cancel₀ _ hp
  have hN : (((a + 2 * b : ℤ) : ℂ) * (z / (-2 * z + 1)) + (b : ℂ)) * (-2 * z + 1) = (a : ℂ) * z + b := by
    push_cast
    linear_combination ((a : ℂ) + 2 * b) * hzp
  have hD : (((2 * (h + d) : ℤ) : ℂ) * (z / (-2 * z + 1)) + (d : ℂ)) * (-2 * z + 1)
      = ((2 * h : ℤ) : ℂ) * z + d := by
    push_cast
    linear_combination (2 * ((h : ℂ) + d)) * hzp
  have e1 : ((a : ℂ) * z + b) / (((2 * h : ℤ) : ℂ) * z + d) =
      (((a + 2 * b : ℤ) : ℂ) * (z / (-2 * z + 1)) + (b : ℂ)) /
      (((2 * (h + d) : ℤ) : ℂ) * (z / (-2 * z + 1)) + (d : ℂ)) := by
    rw [← hN, ← hD, mul_div_mul_right _ _ hp]
  have ex : (I : ℂ) ^ (a * (b - h)) = I ^ ((a + 2 * b) * (b - (h + d))) * I := by
    rw [← zpow_add_one₀ I_ne_zero]
    apply I_zpow_congr
    push_cast
    exact zL_minus _ _ _ _ (zc a b h d hdet)
  rw [e1, H, g2_Linv z hz, ex, ← hD]
  ring

theorem lawG_base (a b d : ℤ) (hdet : a * d - b * (2 * 0) = 1) : LawG a b 0 d := by
  have had : a * d = 1 := by simpa using hdet
  intro z hz
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : (((1 : ℤ) : ℂ) * z + (b : ℂ)) / ((((2 * 0 : ℤ)) : ℂ) * z + ((1 : ℤ) : ℂ)) = z + (b : ℂ) := by
      push_cast; ring
    rw [e, g2_add_int, show (1 : ℤ) * (b - 0) = b by ring]
    push_cast
    ring
  · have e : (((-1 : ℤ) : ℂ) * z + (b : ℂ)) / ((((2 * 0 : ℤ)) : ℂ) * z + ((-1 : ℤ) : ℂ))
        = z + ((-b : ℤ) : ℂ) := by
      push_cast; ring
    rw [e, g2_add_int, show (-1 : ℤ) * (b - 0) = -b by ring]
    push_cast
    ring

theorem lawG_all (n : ℕ) : ∀ a b h d : ℤ, a * d - b * (2 * h) = 1 →
    h.natAbs + d.natAbs ≤ n → LawG a b h d := by
  induction n with
  | zero =>
    intro a b h d hdet hn
    have h0 : h = 0 := by omega
    subst h0
    exact lawG_base a b d hdet
  | succ n ih =>
    intro a b h d hdet hn
    rcases eq_or_ne h 0 with h0 | h0
    · subst h0
      exact lawG_base a b d hdet
    have hd0 : d ≠ 0 := by
      rintro rfl
      have : (1 : ℤ) = 2 * (-(b * h)) := by linear_combination -hdet
      generalize b * h = k at this
      omega
    rcases lt_or_gt_of_ne h0 with hh | hh <;> rcases lt_or_gt_of_ne hd0 with hd | hd
    · -- h < 0, d < 0
      by_cases hc : d < h
      · exact stepTp a b h d hdet (ih a (b - a) h (d - 2 * h) (by linear_combination hdet) (by omega))
      · exact stepLp a b h d hdet (ih (a - 2 * b) b (h - d) d (by linear_combination hdet) (by omega))
    · -- h < 0, d > 0
      by_cases hc : -h < d
      · exact stepTm a b h d hdet (ih a (b + a) h (d + 2 * h) (by linear_combination hdet) (by omega))
      · exact stepLm a b h d hdet (ih (a + 2 * b) b (h + d) d (by linear_combination hdet) (by omega))
    · -- h > 0, d < 0
      by_cases hc : h < -d
      · exact stepTm a b h d hdet (ih a (b + a) h (d + 2 * h) (by linear_combination hdet) (by omega))
      · exact stepLm a b h d hdet (ih (a + 2 * b) b (h + d) d (by linear_combination hdet) (by omega))
    · -- h > 0, d > 0
      by_cases hc : h < d
      · exact stepTp a b h d hdet (ih a (b - a) h (d - 2 * h) (by linear_combination hdet) (by omega))
      · exact stepLp a b h d hdet (ih (a - 2 * b) b (h - d) d (by linear_combination hdet) (by omega))

/-- **THE LEMMA, closed**: f32 = η(4z)²η(8z)² is weight 2 for all of Γ0(32), trivial character. -/
theorem f32_Gamma0_32 (a b c d : ℤ) (hdet : a * d - b * c = 1) (h32 : 32 ∣ c) (z : ℂ)
    (hz : 0 < z.im) :
    f32 ((a * z + b) / (c * z + d)) = (c * z + d) ^ 2 * f32 z := by
  obtain ⟨k, rfl⟩ := h32
  have hL := lawG_all _ a (4 * b) (4 * k) d (by linear_combination hdet) le_rfl
  have h4z : 0 < (4 * z).im := by simp; linarith
  have H := hL (4 * z) h4z
  have e : (4 : ℂ) * ((a * z + b) / (((32 * k : ℤ) : ℂ) * z + d)) =
      ((a : ℂ) * (4 * z) + ((4 * b : ℤ) : ℂ)) / ((((2 * (4 * k)) : ℤ) : ℂ) * (4 * z) + d) := by
    rw [show ((((2 * (4 * k)) : ℤ) : ℂ) * (4 * z) + d) = ((32 * k : ℤ) : ℂ) * z + d by push_cast; ring,
      mul_div_assoc']
    congr 1
    push_cast
    ring
  have hI : (I : ℂ) ^ (a * (4 * b - 4 * k)) = 1 := by
    rw [show a * (4 * b - 4 * k) = 4 * (a * (b - k)) by ring, zpow_mul,
      show ((4 : ℤ)) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_pow_four, one_zpow]
  rw [f32_eq_g2, e, H, hI, ← f32_eq_g2 z,
    show ((((2 * (4 * k)) : ℤ) : ℂ) * (4 * z) + d) = ((32 * k : ℤ) : ℂ) * z + d by push_cast; ring]
  ring

#print axioms f32_Gamma0_32


/-!
# GAP-P, the period map WITHOUT contour integrals (/solve#2 step 2, Claude Opus 5.5)

If F is a primitive of f on ℍ (F' = f) and f has the weight-2 law under γ = [[a,b],[c,d]] (det 1),
then F ∘ γ − F has derivative f(γz)/(cz+d)² − f(z) = 0, so it is a CONSTANT P(γ) on the connected
upper half-plane. Every modular symbol is then a difference of (boundary values of) F, and the
Manin 2-term / 3-term relations telescope. With f32_Gamma0_32 (CLEAN) this is the period map of f32.
-/

open Complex

namespace PeriodConst

theorem den_ne (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    (c : ℂ) * z + d ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  rcases him with hc | hz0
  · subst hc
    have hre := congrArg Complex.re h
    simp at hre
    subst hre
    simp at hdet
  · linarith

theorem mob_im_pos (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    0 < ((a * z + b) / (c * z + d)).im := by
  have hden := den_ne a b c d hdet z hz
  rw [Complex.div_im]
  have hn : 0 < Complex.normSq ((c : ℂ) * z + d) := Complex.normSq_pos.mpr hden
  have key : (((a : ℂ) * z + b).im * ((c : ℂ) * z + d).re - ((a : ℂ) * z + b).re * ((c : ℂ) * z + d).im)
      = z.im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.add_re,
      Complex.mul_re]
    have hd' : ((a : ℝ) * d - b * c) = 1 := by exact_mod_cast hdet
    linear_combination z.im * hd'
  have : ((a : ℂ) * z + b).im * ((c : ℂ) * z + d).re / Complex.normSq ((c : ℂ) * z + d) -
      ((a : ℂ) * z + b).re * ((c : ℂ) * z + d).im / Complex.normSq ((c : ℂ) * z + d) =
      z.im / Complex.normSq ((c : ℂ) * z + d) := by
    rw [← key]; ring
  rw [this]
  exact div_pos hz hn

/-- derivative of the Möbius map (det 1): 1/(cz+d)². -/
theorem mob_hasDeriv (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    HasDerivAt (fun w : ℂ => ((a : ℂ) * w + b) / ((c : ℂ) * w + d)) (1 / ((c : ℂ) * z + d) ^ 2) z := by
  have hden := den_ne a b c d hdet z hz
  have h1 : HasDerivAt (fun w : ℂ => (a : ℂ) * w + b) (a : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => (c : ℂ) * w + d) (c : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (c : ℂ)).add_const (d : ℂ)
  have h := h1.div h2 hden
  have hd' : ((a : ℂ) * d - b * c) = 1 := by exact_mod_cast hdet
  have e : (1 / ((c : ℂ) * z + d) ^ 2) =
      ((a : ℂ) * ((c : ℂ) * z + d) - ((a : ℂ) * z + b) * (c : ℂ)) / ((c : ℂ) * z + d) ^ 2 := by
    congr 1; linear_combination -hd'
  rw [e]; exact h

/-- **The period map is a constant**: F(γz) = F(z) + P(γ) on all of ℍ. -/
theorem period_const (f F : ℂ → ℂ) (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hmod : ∀ z : ℂ, 0 < z.im → f ((a * z + b) / (c * z + d)) = (c * z + d) ^ 2 * f z) :
    ∃ P : ℂ, ∀ z : ℂ, 0 < z.im → F ((a * z + b) / (c * z + d)) = F z + P := by
  set S : Set ℂ := {z : ℂ | 0 < z.im}
  have hSo : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hSc : IsPreconnected S := (convex_halfSpace_im_gt 0).isPreconnected
  have hg : ∀ z ∈ S, HasDerivAt (fun w : ℂ => F (((a : ℂ) * w + b) / ((c : ℂ) * w + d)) - F w) 0 z := by
    intro z hz
    have hm := mob_hasDeriv a b c d hdet z hz
    have hFγ := (hF _ (mob_im_pos a b c d hdet z hz)).comp z hm
    have h := hFγ.sub (hF z hz)
    have hden := den_ne a b c d hdet z hz
    have h0 : f (((a : ℂ) * z + b) / ((c : ℂ) * z + d)) * (1 / ((c : ℂ) * z + d) ^ 2) - f z = 0 := by
      rw [hmod z hz, mul_comm (((c : ℂ) * z + d) ^ 2) (f z), mul_assoc, mul_one_div_cancel
        (pow_ne_zero 2 hden), mul_one, sub_self]
    rw [h0] at h
    exact h
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => F (((a : ℂ) * w + b) / ((c : ℂ) * w + d)) - F w) S :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  have hderiv : S.EqOn (deriv (fun w : ℂ => F (((a : ℂ) * w + b) / ((c : ℂ) * w + d)) - F w)) 0 :=
    fun z hz => (hg z hz).deriv
  have hI : (I : ℂ) ∈ S := by show 0 < I.im; simp
  refine ⟨F (((a : ℂ) * I + b) / ((c : ℂ) * I + d)) - F I, fun z hz => ?_⟩
  have := hSo.is_const_of_deriv_eq_zero hSc hdiff hderiv hz hI
  linear_combination this

end PeriodConst

/-! ## Target 1: a primitive of f32 on ℍ (Morera on the disc, pulled back by the Cayley map). -/

theorem f32_diffAt (w : ℂ) (hw : 0 < w.im) : DifferentiableAt ℂ f32 w := by
  have h4 : (4 * w) ∈ upperHalfPlaneSet := by show 0 < (4 * w).im; simp; linarith
  have h8 : (8 * w) ∈ upperHalfPlaneSet := by show 0 < (8 * w).im; simp; linarith
  have c4 : DifferentiableAt ℂ (fun z : ℂ => η (4 * z)) w :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet h4).comp w (by fun_prop)
  have c8 : DifferentiableAt ℂ (fun z : ℂ => η (8 * z)) w :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet h8).comp w (by fun_prop)
  unfold f32
  exact (c4.pow 2).mul (c8.pow 2)

theorem one_sub_ne (w : ℂ) (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have : w = 1 := by linear_combination -h
  rw [this, norm_one] at hw
  exact lt_irrefl _ hw

theorem cayInv_im (w : ℂ) (hw : ‖w‖ < 1) : 0 < (I * (1 + w) / (1 - w)).im := by
  have hne := one_sub_ne w hw
  have hn : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hne
  have hsq : w.re * w.re + w.im * w.im < 1 := by
    have h1 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    exact h1
  rw [mul_div_assoc, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.div_re]
  have e : (1 + w).re * (1 - w).re / Complex.normSq (1 - w) + (1 + w).im * (1 - w).im /
      Complex.normSq (1 - w) = (1 - (w.re * w.re + w.im * w.im)) / Complex.normSq (1 - w) := by
    rw [← add_div]; congr 1; simp; ring
  rw [e]
  exact div_pos (by linarith) hn

theorem cay_mem (z : ℂ) (hz : 0 < z.im) : (z - I) / (z + I) ∈ Metric.ball (0 : ℂ) 1 := by
  have hne : z + I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  rw [Metric.mem_ball, dist_zero_right, norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  have h2 : ‖z - I‖ ^ 2 < ‖z + I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2

/-- The pulled-back integrand on the unit disc. -/
noncomputable def gC (w : ℂ) : ℂ := f32 (I * (1 + w) / (1 - w)) * (2 * I / (1 - w) ^ 2)

theorem gC_diffOn : DifferentiableOn ℂ gC (Metric.ball 0 1) := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hne := one_sub_ne w hw
  have hk : DifferentiableAt ℂ (fun w : ℂ => I * (1 + w) / (1 - w)) w :=
    ((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id)).div
      ((differentiableAt_const _).sub differentiableAt_id) hne
  have hf : DifferentiableAt ℂ (fun w : ℂ => f32 (I * (1 + w) / (1 - w))) w :=
    DifferentiableAt.comp (g := f32) w (f32_diffAt _ (cayInv_im w hw)) hk
  have hq : DifferentiableAt ℂ (fun w : ℂ => 2 * I / (1 - w) ^ 2) w :=
    (differentiableAt_const _).div (((differentiableAt_const _).sub differentiableAt_id).pow 2)
      (pow_ne_zero 2 hne)
  exact (hf.mul hq).differentiableWithinAt

theorem exists_F32 : ∃ F : ℂ → ℂ, ∀ z : ℂ, 0 < z.im → HasDerivAt F (f32 z) z := by
  obtain ⟨G, hG⟩ := gC_diffOn.isExactOn_ball
  refine ⟨fun z => G ((z - I) / (z + I)), fun z hz => ?_⟩
  have hne : z + I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hc : HasDerivAt (fun z : ℂ => (z - I) / (z + I)) (2 * I / (z + I) ^ 2) z := by
    have h1 : HasDerivAt (fun z : ℂ => z - I) 1 z := (hasDerivAt_id z).sub_const I
    have h2 : HasDerivAt (fun z : ℂ => z + I) 1 z := (hasDerivAt_id z).add_const I
    have h := h1.div h2 hne
    have e : (2 * I / (z + I) ^ 2) = (1 * (z + I) - (z - I) * 1) / (z + I) ^ 2 := by
      congr 1; ring
    rw [e]; exact h
  have hGz := (hG _ (cay_mem z hz)).comp z hc
  have hk : I * (1 + (z - I) / (z + I)) / (1 - (z - I) / (z + I)) = z := by
    field_simp
    all_goals (ring_nf; try simp only [Complex.I_sq]; try ring)
  have h1c : 1 - (z - I) / (z + I) = 2 * I / (z + I) := by field_simp; ring
  have hval : gC ((z - I) / (z + I)) * (2 * I / (z + I) ^ 2) = f32 z := by
    unfold gC
    rw [hk, h1c]
    field_simp
    all_goals (ring_nf; try simp only [Complex.I_sq]; try ring)
  rw [hval] at hGz
  exact hGz

/-- **Target 1.** The primitive F32 of f32 on ℍ. -/
noncomputable def F32 : ℂ → ℂ := Classical.choose exists_F32

theorem F32_hasDerivAt (z : ℂ) (hz : 0 < z.im) : HasDerivAt F32 (f32 z) z :=
  Classical.choose_spec exists_F32 z hz

/-- **Target 1b.** The period map: F32 ∘ γ − F32 is constant on ℍ for every γ ∈ Γ0(32). -/
theorem F32_period (a b c d : ℤ) (hdet : a * d - b * c = 1) (h32 : 32 ∣ c) :
    ∃ P : ℂ, ∀ z : ℂ, 0 < z.im → F32 ((a * z + b) / (c * z + d)) = F32 z + P :=
  PeriodConst.period_const f32 F32 a b c d hdet F32_hasDerivAt
    (fun z hz => f32_Gamma0_32 a b c d hdet h32 z hz)

#print axioms F32_hasDerivAt
#print axioms F32_period
