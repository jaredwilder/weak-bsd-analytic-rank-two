import Mathlib
/-! THINK BIGGER s16 (Gamma0(N) for every eta-quotient curve): the S-side of ANY eta-quotient. For any finite set of
levels S (all positive) and ANY exponent function e, ∏ η(-1/(m z))^{e m} = ∏ ((√i)⁻¹ √(m z) η(m z))^{e m} on the
upper half-plane. With js15's T-side this is the whole transformation input of the Ligozat criterion. -/

open Complex ModularForm
open UpperHalfPlane hiding I
open scoped Real

theorem eta_neg_inv_mul (m : ℕ) (hm : 0 < m) (z : ℂ) (hz : 0 < z.im) :
    η (-1 / (m * z)) = (sqrt I)⁻¹ * (sqrt (m * z) * η (m * z)) := by
  have hmem : (m : ℂ) * z ∈ upperHalfPlaneSet := by
    show 0 < ((m : ℂ) * z).im
    rw [Complex.mul_im]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hm) hz
  have h := eta_comp_eq_csqrt_I_inv hmem
  simpa using h

/-- GENERAL Fricke law for ANY eta-quotient of level N: under W_N (z ↦ -1/(N z)) each factor η(m·) becomes the
complementary factor η((N/m)·) times (√i)⁻¹ √((N/m) z). This is the functional equation of the form's L-function
(the analytic FE we hand-built for E5 in ga28, now for every eta-quotient at once). -/
theorem etaProd_fricke (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ m ∣ N)
    (e : ℕ → ℕ) (z : ℂ) (hz : 0 < z.im) :
    ∏ m ∈ S, η (m * (-1 / (N * z))) ^ e m =
      ∏ m ∈ S, ((sqrt I)⁻¹ * (sqrt (((N / m : ℕ) : ℂ) * z) * η (((N / m : ℕ) : ℂ) * z))) ^ e m := by
  refine Finset.prod_congr rfl (fun m hm => ?_)
  obtain ⟨hm0, hmN⟩ := hS m hm
  have hd0 : 0 < N / m := Nat.div_pos (Nat.le_of_dvd hN hmN) hm0
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hd' : ((N / m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hNm : ((N : ℕ) : ℂ) = (m : ℂ) * ((N / m : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hmN).symm
  have key : (m : ℂ) * (-1 / (N * z)) = -1 / (((N / m : ℕ) : ℂ) * z) := by
    rw [hNm]
    field_simp
  rw [key, eta_neg_inv_mul (N / m) hd0 z hz]

/-- 32a's form η(4z)²η(8z)² under W_32: the 4-factor and 8-factor swap. -/
example (z : ℂ) (hz : 0 < z.im) :
    ∏ m ∈ ({4, 8} : Finset ℕ), η (m * (-1 / ((32 : ℕ) * z))) ^ (2 : ℕ) =
      ∏ m ∈ ({4, 8} : Finset ℕ),
        ((sqrt I)⁻¹ * (sqrt (((32 / m : ℕ) : ℂ) * z) * η (((32 / m : ℕ) : ℂ) * z))) ^ (2 : ℕ) :=
  etaProd_fricke 32 (by norm_num) {4, 8} (by decide) (fun _ => 2) z hz


theorem csqrt_sq' {w : ℂ} (hw : w ≠ 0) : sqrt w ^ 2 = w := by
  rw [sqrt_eq_exp hw, ← exp_nat_mul]
  push_cast
  ring_nf
  exact exp_log hw

/-- 32a's form g(z) = η(4z)²η(8z)² is a W_32 eigenform: g(-1/(32z)) = -32 z² g(z), the Fricke sign that is the
functional equation of L(32a, s). -/
theorem fricke_32a (z : ℂ) (hz : 0 < z.im) :
    η (4 * (-1 / (32 * z))) ^ 2 * η (8 * (-1 / (32 * z))) ^ 2 =
      -(32 * z ^ 2) * (η (4 * z) ^ 2 * η (8 * z) ^ 2) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h4 : (4 : ℂ) * (-1 / (32 * z)) = -1 / (8 * z) := by field_simp; ring
  have h8 : (8 : ℂ) * (-1 / (32 * z)) = -1 / (4 * z) := by field_simp; ring
  have e8 := eta_neg_inv_mul 8 (by norm_num) z hz
  have e4 := eta_neg_inv_mul 4 (by norm_num) z hz
  push_cast at e8 e4
  rw [h4, h8, e8, e4]
  have h8z : (8 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz0
  have h4z : (4 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz0
  simp only [mul_pow, inv_pow, csqrt_sq' I_ne_zero, csqrt_sq' h8z, csqrt_sq' h4z, Complex.inv_I]
  ring_nf
  simp only [Complex.I_sq]
  ring


/-- KBK s19 r1: 32a's KERNEL FE on the imaginary axis, straight from fricke_32a. With F(t) = g(i t),
g = η(4·)²η(8·)²: F(1/(32 t)) = 32 t² F(t) for t > 0 — the scaled kernel FE (level 32, sign +1, rank 0)
of the exact shape pair_of_scaled_kernel consumes. -/
theorem kernel_FE_32a (t : ℝ) (ht : 0 < t) :
    η (4 * (I * ((1 / (32 * t) : ℝ) : ℂ))) ^ 2 * η (8 * (I * ((1 / (32 * t) : ℝ) : ℂ))) ^ 2 =
      32 * (t : ℂ) ^ 2 * (η (4 * (I * t)) ^ 2 * η (8 * (I * t)) ^ 2) := by
  have hz : 0 < (I * (t : ℂ)).im := by simpa using ht
  have hI : I * (((1 / (32 * t) : ℝ)) : ℂ) = -1 / (32 * (I * t)) := by
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [hI, fricke_32a (I * t) hz]
  ring_nf
  simp [Complex.I_sq]

#print axioms kernel_FE_32a
