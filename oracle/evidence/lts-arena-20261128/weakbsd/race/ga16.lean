import FormalConjectures.WeakBSDPriv.E32Close
/-! GAP A piece 15: per-term ζ-form of the dual lattice coefficient and the list-sum HasSum engine. -/

open HurwitzZeta Real Complex

noncomputable def ζ20 : ℂ := cexp (2 * Real.pi * I / 20)

theorem ζ20_pow (k : ℕ) : ζ20 ^ k = cexp (2 * Real.pi * I * k / 20) := by
  unfold ζ20; rw [← Complex.exp_nat_mul]; congr 1; ring

theorem expζ (k : ℤ) : cexp (2 * Real.pi * I * k / 20) = ζ20 ^ ((k % 20).toNat) := by
  have hk : k = 20 * (k / 20) + k % 20 := by omega
  have h0 : 0 ≤ k % 20 := Int.emod_nonneg k (by norm_num)
  rw [ζ20_pow]
  have : ((((k % 20).toNat : ℕ) : ℤ) : ℂ) = ((k % 20 : ℤ) : ℂ) := by rw [Int.toNat_of_nonneg h0]
  have e : 2 * (Real.pi : ℂ) * I * (k : ℂ) / 20 =
      ((k / 20 : ℤ) : ℂ) * (2 * Real.pi * I) + 2 * Real.pi * I * ((k % 20 : ℤ) : ℂ) / 20 := by
    conv_lhs => rw [hk]
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  congr 1
  rw [← this]; push_cast; ring

/-- the list-sum HasSum engine -/
theorem hasSum_list_map {α β : Type*} (L : List α) (f : α → β → ℂ) (g : α → ℂ)
    (h : ∀ t ∈ L, HasSum (f t) (g t)) : HasSum (fun b => (L.map (fun t => f t b)).sum) (L.map g).sum := by
  induction L with
  | nil => simpa using hasSum_zero
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun t ht => h t (by simp [ht])))

/-- one dual term in ζ-form: e(p m/20)·e^{-πm²x}·(−i n e(q n/20) e^{−πn²x}) = −i n ζ^((pm+qn) mod 20) e^{−π(m²+n²)x} -/
theorem dual_term (p q m n : ℤ) (x : ℝ) :
    (cexp (2 * π * I * ((p : ℝ) / 20 : ℝ) * m) * rexp (-π * m ^ 2 * x)) *
      (-I * n * cexp (2 * π * I * ((q : ℝ) / 20 : ℝ) * n) * rexp (-π * n ^ 2 * x)) =
    -I * n * ζ20 ^ (((p * m + q * n) % 20).toNat) * rexp (-π * (m ^ 2 + n ^ 2) * x) := by
  rw [← expζ]
  have e1 : cexp (2 * π * I * ((p : ℝ) / 20 : ℝ) * m) * cexp (2 * π * I * ((q : ℝ) / 20 : ℝ) * n) =
      cexp (2 * π * I * ((p * m + q * n : ℤ) : ℂ) / 20) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : (rexp (-π * m ^ 2 * x) : ℂ) * (rexp (-π * n ^ 2 * x) : ℂ) = (rexp (-π * (m ^ 2 + n ^ 2) * x) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  rw [← e1, ← e2]
  ring

theorem cos_terms_norm_summable (a : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => ‖cexp (2 * π * I * a * n) * rexp (-π * n ^ 2 * t)‖ := by
  have h := summable_abs_iff.2 (hasSum_int_evenKernel 0 ht).summable
  refine h.congr (fun n => ?_)
  rw [norm_mul, Complex.norm_exp]
  have : (2 * ↑π * I * ↑a * ↑n : ℂ).re = 0 := by simp
  rw [this, Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simp

theorem sin_terms_norm_summable (b : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => ‖-I * n * cexp (2 * π * I * b * n) * rexp (-π * n ^ 2 * t)‖ := by
  have h := summable_abs_iff.2 (hasSum_int_oddKernel 0 ht).summable
  refine h.congr (fun n => ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp]
  have : (2 * ↑π * I * ↑b * ↑n : ℂ).re = 0 := by simp
  rw [this, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_intCast]
  simp [abs_mul]

theorem dual_product_hasSum (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ => (cexp (2 * π * I * a * mn.1) * rexp (-π * mn.1 ^ 2 * t)) *
        (-I * mn.2 * cexp (2 * π * I * b * mn.2) * rexp (-π * mn.2 ^ 2 * t)))
      ((cosKernel a t : ℂ) * (sinKernel b t : ℂ)) := by
  have hs := summable_mul_of_summable_norm (cos_terms_norm_summable a ht) (sin_terms_norm_summable b ht)
  have H := HasSum.mul (hasSum_int_cosKernel a ht) (hasSum_int_sinKernel b ht) hs
  exact H

def T : List (ℤ × ℕ × ℕ) := [(1, 0, 1), (0, 2, 19), (0, 0, 5), (-1, 2, 3), (1, 0, 9), (-1, 2, 7), (1, 0, 13), (0, 2, 11), (1, 0, 17), (1, 2, 15), (-1, 4, 1), (-1, 6, 19), (1, 4, 5), (0, 6, 3), (-1, 4, 9), (0, 6, 7), (0, 4, 13), (-1, 6, 11), (0, 4, 17), (1, 6, 15), (0, 8, 1), (1, 10, 19), (1, 8, 5), (1, 10, 3), (0, 8, 9), (1, 10, 7), (-1, 8, 13), (1, 10, 11), (-1, 8, 17), (0, 10, 15), (0, 12, 1), (-1, 14, 19), (1, 12, 5), (0, 14, 3), (0, 12, 9), (0, 14, 7), (-1, 12, 13), (-1, 14, 11), (-1, 12, 17), (1, 14, 15), (-1, 16, 1), (0, 18, 19), (1, 16, 5), (-1, 18, 3), (-1, 16, 9), (-1, 18, 7), (0, 16, 13), (0, 18, 11), (0, 16, 17), (1, 18, 15)]
noncomputable def SD (r1 r2 : ℕ) : ℂ := (T.map (fun t => (t.1 : ℂ) * ζ20 ^ ((t.2.1 * r1 + t.2.2 * r2) % 20))).sum


/-! GAP A piece 16: the dual kernel Gk (built from the table T) as a lattice sum with coefficient
−i·n·S(m mod 20, n mod 20)·e^{−π(m²+n²)x}. -/

noncomputable def Gk (x : ℝ) : ℂ :=
  (T.map (fun t => (t.1 : ℂ) * ((cosKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x *
    sinKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x : ℝ) : ℂ))).sum

theorem zeta_exp_congr (p q : ℕ) (m n : ℤ) :
    ζ20 ^ ((((p : ℤ) * m + (q : ℤ) * n) % 20).toNat) =
      ζ20 ^ ((p * (m % 20).toNat + q * (n % 20).toNat) % 20) := by
  have hm : 0 ≤ m % 20 := Int.emod_nonneg m (by norm_num)
  have hn : 0 ≤ n % 20 := Int.emod_nonneg n (by norm_num)
  congr 1
  have h1 : ((p : ℤ) * m + (q : ℤ) * n) % 20 = ((p : ℤ) * (m % 20) + (q : ℤ) * (n % 20)) % 20 := by
    have : (p : ℤ) * m + (q : ℤ) * n ≡ (p : ℤ) * (m % 20) + (q : ℤ) * (n % 20) [ZMOD 20] :=
      Int.ModEq.add (Int.ModEq.mul_left _ (Int.mod_modEq m 20).symm)
        (Int.ModEq.mul_left _ (Int.mod_modEq n 20).symm)
    exact this
  rw [h1]
  have h2 : (p : ℤ) * (m % 20) + (q : ℤ) * (n % 20) = (((p * (m % 20).toNat + q * (n % 20).toNat) : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hn]
  rw [h2]; omega
  

theorem Gk_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun mn : ℤ × ℤ => -I * mn.2 * SD (mn.1 % 20).toNat (mn.2 % 20).toNat *
      rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)) (Gk x) := by
  have H := hasSum_list_map T
    (fun t (mn : ℤ × ℤ) => (t.1 : ℂ) * ((cexp (2 * π * I * ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) * mn.1) *
        rexp (-π * mn.1 ^ 2 * x)) *
      (-I * mn.2 * cexp (2 * π * I * ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) * mn.2) * rexp (-π * mn.2 ^ 2 * x))))
    (fun t => (t.1 : ℂ) * ((cosKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x *
      sinKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x : ℝ) : ℂ))
    (fun t _ => by
      have := (dual_product_hasSum ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20) ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20) hx).mul_left (t.1 : ℂ)
      push_cast at this ⊢
      exact this)
  refine H.congr_fun ?_
  intro mn
  simp only [dual_term, SD]
  have hf : ∀ t : ℤ × ℕ × ℕ, (t.1 : ℂ) * (-I * (mn.2 : ℂ) * ζ20 ^ (((t.2.1 : ℤ) * mn.1 + (t.2.2 : ℤ) * mn.2) % 20).toNat *
      ((rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x) : ℝ) : ℂ)) =
      ((t.1 : ℂ) * ζ20 ^ ((t.2.1 * (mn.1 % 20).toNat + t.2.2 * (mn.2 % 20).toNat) % 20)) *
        (-I * (mn.2 : ℂ) * ((rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x) : ℝ) : ℂ)) := by
    intro t; rw [zeta_exp_congr]; ring
  rw [List.map_congr_left (fun t _ => hf t), List.sum_map_mul_right]
  ring

#print axioms Gk_hasSum
