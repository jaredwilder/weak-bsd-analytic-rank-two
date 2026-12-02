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

/-- THE OPEN LEMMA, refired: OPEN at exactly one point-evaluation per generator of Γ0(32)/±1. -/
theorem f32_Gamma0_32 (a b c d : ℤ) (hdet : a * d - b * c = 1) (h32 : 32 ∣ c) (z : ℂ)
    (hz : 0 < z.im) :
    f32 ((a * z + b) / (c * z + d)) = (c * z + d) ^ 2 * f32 z := by
  have h8 : (8 : ℤ) ∣ c := dvd_trans (by norm_num) h32
  have hpt : f32 ((a * I + b) / (c * I + d)) = (c * I + d) ^ 2 * f32 I := by
    sorry
  exact f32_law_of_one_point a b c d hdet h8 I (by simp) hpt z hz

#print axioms f32_law_of_one_point
#print axioms f32_Gamma0_32
