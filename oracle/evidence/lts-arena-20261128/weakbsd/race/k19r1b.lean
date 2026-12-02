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


/-- GENERAL self-dual reindex (idea 5): when the level set is closed under m ↦ N/m and the exponents are
self-dual (e(N/m) = e(m)), the complementary eta factors produced by W_N reassemble the SAME eta-quotient.
With etaProd_fricke this makes every self-dual eta-quotient a W_N eigenform (11a, 14a, 15a, 20a, 24a, 27a, 32a,
36a ...). -/
theorem etaProd_selfdual (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ m ∣ N)
    (hinv : ∀ m ∈ S, N / m ∈ S) (e : ℕ → ℕ) (he : ∀ m ∈ S, e (N / m) = e m) (z : ℂ) :
    ∏ m ∈ S, η (((N / m : ℕ) : ℂ) * z) ^ e m = ∏ m ∈ S, η ((m : ℂ) * z) ^ e m := by
  apply Finset.prod_nbij' (fun m => N / m) (fun m => N / m)
  · intro m hm; exact hinv m hm
  · intro m hm; exact hinv m hm
  · intro m hm; exact Nat.div_div_self (hS m hm).2 hN.ne'
  · intro m hm; exact Nat.div_div_self (hS m hm).2 hN.ne'
  · intro m hm
    rw [he m hm]


/-- GENERAL W_N eigen-law for every self-dual eta-quotient: g(-1/(Nz)) = (explicit weight factor) * g(z). -/
theorem etaProd_W_eigen (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ m ∣ N)
    (hinv : ∀ m ∈ S, N / m ∈ S) (e : ℕ → ℕ) (he : ∀ m ∈ S, e (N / m) = e m) (z : ℂ) (hz : 0 < z.im) :
    ∏ m ∈ S, η (m * (-1 / (N * z))) ^ e m =
      (∏ m ∈ S, ((sqrt I)⁻¹ * sqrt (((N / m : ℕ) : ℂ) * z)) ^ e m) * ∏ m ∈ S, η ((m : ℂ) * z) ^ e m := by
  rw [etaProd_fricke N hN S hS e z hz, ← etaProd_selfdual N hN S hS hinv e he z, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun m _ => ?_)
  rw [← mul_pow, mul_assoc]

theorem csqrt_sq' {w : ℂ} (hw : w ≠ 0) : sqrt w ^ 2 = w := by
  rw [sqrt_eq_exp hw, ← exp_nat_mul]
  push_cast
  ring_nf
  exact exp_log hw

/-- GENERAL closed-form W_N law for every self-dual eta-quotient with EVEN exponents e = 2a (all weight-k
newforms of the classical eta-quotient curves): g(-1/(Nz)) = ∏ (-i (N/m) z)^{a m} · g(z). No square roots left.
32a: a = 1 at 4, 8 gives (-8iz)(-4iz) = -32 z². -/
theorem etaProd_W_even (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ m ∣ N)
    (hinv : ∀ m ∈ S, N / m ∈ S) (a : ℕ → ℕ) (ha : ∀ m ∈ S, a (N / m) = a m) (z : ℂ) (hz : 0 < z.im) :
    ∏ m ∈ S, η (m * (-1 / (N * z))) ^ (2 * a m) =
      (∏ m ∈ S, (-I * (((N / m : ℕ) : ℂ) * z)) ^ a m) * ∏ m ∈ S, η ((m : ℂ) * z) ^ (2 * a m) := by
  rw [etaProd_W_eigen N hN S hS hinv (fun m => 2 * a m) (fun m hm => by simp only [ha m hm]) z hz]
  congr 1
  refine Finset.prod_congr rfl (fun m hm => ?_)
  obtain ⟨hm0, hmN⟩ := hS m hm
  have hd0 : 0 < N / m := Nat.div_pos (Nat.le_of_dvd hN hmN) hm0
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hw : ((N / m : ℕ) : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast hd0.ne') hz0
  rw [pow_mul]
  congr 1
  rw [mul_pow, inv_pow, csqrt_sq' I_ne_zero, csqrt_sq' hw, Complex.inv_I]


/-- GENERAL kernel FE for EVERY self-dual even eta-quotient (the pair_of_scaled_kernel input for each
eta-quotient curve: 11a, 14a, 15a, 20a, 24a, 27a, 32a, 36a): with F(t) = ∏ η(m·it)^{2a(m)},
F(1/(N t)) = (∏ ((N/m) t)^{a(m)}) · F(t) for t > 0. -/
theorem etaProd_kernel_FE (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ m ∣ N)
    (hinv : ∀ m ∈ S, N / m ∈ S) (a : ℕ → ℕ) (ha : ∀ m ∈ S, a (N / m) = a m) (t : ℝ) (ht : 0 < t) :
    ∏ m ∈ S, η ((m : ℂ) * (I * ((1 / (N * t) : ℝ) : ℂ))) ^ (2 * a m) =
      (∏ m ∈ S, (((N / m : ℕ) : ℂ) * t) ^ a m) * ∏ m ∈ S, η ((m : ℂ) * (I * t)) ^ (2 * a m) := by
  have hz : 0 < (I * (t : ℂ)).im := by simpa using ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have key : I * (((1 / (N * t) : ℝ)) : ℂ) = -1 / ((N : ℂ) * (I * t)) := by
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [key, etaProd_W_even N hN S hS hinv a ha (I * t) hz]
  congr 1
  refine Finset.prod_congr rfl (fun m _ => ?_)
  congr 1
  rw [show -I * (((N / m : ℕ) : ℂ) * (I * t)) = ((N / m : ℕ) : ℂ) * t * -(I * I) by ring, Complex.I_mul_I]
  ring

#print axioms etaProd_kernel_FE
