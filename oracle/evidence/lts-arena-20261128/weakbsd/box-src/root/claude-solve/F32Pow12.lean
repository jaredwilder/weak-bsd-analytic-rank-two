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

#print axioms eta24_SL
#print axioms eta24_mat
#print axioms f32_pow12_Gamma0_8
#print axioms f32_T
