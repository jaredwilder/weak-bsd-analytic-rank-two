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

def chi5i (n : ℤ) : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1
def chi4i (n : ℤ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
noncomputable def R (r1 r2 : ℕ) : ℂ :=
  if r1 % 2 = 1 ∧ r2 % 2 = 1 then ((-10 * chi4i (r2 : ℤ) * chi5i (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) : ℤ) : ℂ) * ζ20 ^ 5
  else if r1 % 2 = 0 ∧ r2 % 2 = 0 then ((-10 * chi5i (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) * (-1) ^ (r2 / 2) : ℤ) : ℂ)
  else 0


/-! GAP A piece 17: the residue formula R read back in the integers m, n (parity split). -/

theorem ζ20_five' : ζ20 ^ 5 = I := by
  rw [ζ20_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 5 / 20 = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem chi5_half_congr (m n : ℤ) (hp : (m % 2 = n % 2)) :
    chi5i ((((m % 20).toNat ^ 2 + (n % 20).toNat ^ 2) / 2 : ℕ) : ℤ) = chi5i ((m ^ 2 + n ^ 2) / 2) := by
  have ha : 0 ≤ m % 20 := Int.emod_nonneg m (by norm_num)
  have hb : 0 ≤ n % 20 := Int.emod_nonneg n (by norm_num)
  set a := m % 20 with ha'
  set b := n % 20 with hb'
  have hm : m = 20 * (m / 20) + a := by omega
  have hn : n = 20 * (n / 20) + b := by omega
  set q := m / 20
  set q' := n / 20
  have hcast : ((((a.toNat ^ 2 + b.toNat ^ 2) / 2 : ℕ)) : ℤ) = (a ^ 2 + b ^ 2) / 2 := by
    push_cast [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]; rfl
  rw [hcast]
  have hsq : m ^ 2 + n ^ 2 = (a ^ 2 + b ^ 2) + (20 * (q * a + q' * b + 10 * q ^ 2 + 10 * q' ^ 2)) * 2 := by
    rw [hm, hn]; ring
  rw [hsq, Int.add_mul_ediv_right _ _ two_ne_zero]
  unfold chi5i
  have : ((a ^ 2 + b ^ 2) / 2 + 20 * (q * a + q' * b + 10 * q ^ 2 + 10 * q' ^ 2)) % 5 = ((a ^ 2 + b ^ 2) / 2) % 5 := by omega
  rw [this]

theorem R_eq (m n : ℤ) :
    -I * (n : ℂ) * R (m % 20).toNat (n % 20).toNat =
      (if m % 2 = 1 ∧ n % 2 = 1 then ((-10 * n * chi4i n * chi5i ((m ^ 2 + n ^ 2) / 2) : ℤ) : ℂ) else 0) +
      (if m % 2 = 0 ∧ n % 2 = 0 then ((10 * n * chi5i ((m ^ 2 + n ^ 2) / 2) * (-1) ^ ((n % 20).toNat / 2) : ℤ) : ℂ) * I else 0) := by
  have ha : 0 ≤ m % 20 := Int.emod_nonneg m (by norm_num)
  have hb : 0 ≤ n % 20 := Int.emod_nonneg n (by norm_num)
  have p1 : ((m % 20).toNat % 2 = 1 ↔ m % 2 = 1) := by omega
  have p2 : ((n % 20).toNat % 2 = 1 ↔ n % 2 = 1) := by omega
  have p3 : ((m % 20).toNat % 2 = 0 ↔ m % 2 = 0) := by omega
  have p4 : ((n % 20).toNat % 2 = 0 ↔ n % 2 = 0) := by omega
  have c4 : chi4i (((n % 20).toNat : ℕ) : ℤ) = chi4i n := by
    unfold chi4i; rw [Int.toNat_of_nonneg hb]
    have : n % 20 % 4 = n % 4 := by omega
    rw [this]
  unfold R
  by_cases ho : m % 2 = 1 ∧ n % 2 = 1
  · rw [if_pos (by rw [p1, p2]; exact ho), if_pos ho, if_neg (by omega), c4,
      chi5_half_congr m n (by omega), ζ20_five']
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [if_neg (by rw [p1, p2]; exact ho), if_neg ho]
    by_cases he : m % 2 = 0 ∧ n % 2 = 0
    · rw [if_pos (by rw [p3, p4]; exact he), if_pos he, chi5_half_congr m n (by omega)]
      push_cast; ring
    · rw [if_neg (by rw [p3, p4]; exact he), if_neg he]; ring



/-! GAP A piece 18: the even/even half of the dual coefficient sums to ZERO (odd under n ↦ −n). -/

noncomputable def Ceven (x : ℝ) (mn : ℤ × ℤ) : ℂ :=
  if mn.1 % 2 = 0 ∧ mn.2 % 2 = 0 then
    ((10 * mn.2 * chi5i ((mn.1 ^ 2 + mn.2 ^ 2) / 2) * (-1) ^ ((mn.2 % 20).toNat / 2) : ℤ) : ℂ) * I *
      rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)
  else 0

theorem negpow_congr (n : ℤ) (hn : n % 2 = 0) :
    ((-1 : ℤ) ^ (((-n) % 20).toNat / 2)) = (-1) ^ ((n % 20).toNat / 2) := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (n % 20).toNat / 2)]
  congr 1
  omega

theorem Ceven_odd (x : ℝ) (m n : ℤ) : Ceven x (m, -n) = -Ceven x (m, n) := by
  unfold Ceven
  simp only
  by_cases h : m % 2 = 0 ∧ n % 2 = 0
  · rw [if_pos ⟨h.1, by omega⟩, if_pos h, negpow_congr n h.2]
    push_cast; ring
  · rw [if_neg (by omega), if_neg h]; ring

theorem Ceven_tsum_zero (x : ℝ) : ∑' mn : ℤ × ℤ, Ceven x mn = 0 := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun v => (v.1, -v.2), fun v => (v.1, -v.2), fun v => by simp, fun v => by simp⟩
  have h := Equiv.tsum_eq e (Ceven x)
  have h2 : ∑' mn : ℤ × ℤ, Ceven x (e mn) = -∑' mn : ℤ × ℤ, Ceven x mn := by
    rw [← tsum_neg]; refine tsum_congr (fun mn => ?_)
    show Ceven x (mn.1, -mn.2) = -Ceven x mn
    exact Ceven_odd x mn.1 mn.2
  rw [h2] at h
  have : (2 : ℂ) * ∑' mn : ℤ × ℤ, Ceven x mn = 0 := by linear_combination -h
  simpa using this



/-! GAP A piece 19: Gk splits as (odd/odd part) + (even/even part = 0); the odd/odd part reindexed by
(a, b) ↦ (a − b, a + b) is −10·Σ hw(a,b)·χ₅(a²+b²)·e^{−2π(a²+b²)x}. -/

noncomputable def Codd (x : ℝ) (mn : ℤ × ℤ) : ℂ :=
  if mn.1 % 2 = 1 ∧ mn.2 % 2 = 1 then
    ((-10 * mn.2 * chi4i mn.2 * chi5i ((mn.1 ^ 2 + mn.2 ^ 2) / 2) : ℤ) : ℂ) * rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)
  else 0

theorem coef_split (x : ℝ) (hSD : ∀ r1 r2 : ℕ, r1 < 20 → r2 < 20 → SD r1 r2 = R r1 r2) (mn : ℤ × ℤ) :
    -I * mn.2 * SD (mn.1 % 20).toNat (mn.2 % 20).toNat * rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x) =
      Codd x mn + Ceven x mn := by
  rw [hSD _ _ (by omega) (by omega), R_eq]
  unfold Codd Ceven
  split_ifs <;> ring

theorem Gk_eq_odd_tsum {x : ℝ} (hx : 0 < x) (hSD : ∀ r1 r2 : ℕ, r1 < 20 → r2 < 20 → SD r1 r2 = R r1 r2)
    (hsum : Summable (Ceven x)) : Gk x = ∑' mn, Codd x mn := by
  have H := Gk_hasSum hx
  have H' : HasSum (fun mn => Codd x mn + Ceven x mn) (Gk x) := H.congr_fun (fun mn => (coef_split x hSD mn).symm)
  have hodd : Summable (Codd x) := by
    have := H'.summable.sub hsum
    simpa using this
  rw [← H'.tsum_eq, Summable.tsum_add hodd hsum, Ceven_tsum_zero, add_zero]

/-- the odd/odd reindex -/
theorem Codd_reindex (x : ℝ) :
    ∑' mn, Codd x mn = ∑' ab : ℤ × ℤ, Codd x (ab.1 - ab.2, ab.1 + ab.2) := by
  have hinj : Function.Injective (fun ab : ℤ × ℤ => (ab.1 - ab.2, ab.1 + ab.2)) := by
    intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  refine (hinj.tsum_eq ?_).symm
  intro mn hmn
  by_cases h : mn.1 % 2 = 1 ∧ mn.2 % 2 = 1
  · exact ⟨((mn.1 + mn.2) / 2, (mn.2 - mn.1) / 2), by simp only; exact Prod.ext (by omega) (by omega)⟩
  · exact absurd (show Codd x mn = 0 by unfold Codd; rw [if_neg h]) hmn

theorem Codd_at (x : ℝ) (a b : ℤ) :
    Codd x (a - b, a + b) = ((-10 * ((a + b) * chi4i (a + b)) * chi5i (a ^ 2 + b ^ 2) : ℤ) : ℂ) *
      rexp (-π * (2 * (a ^ 2 + b ^ 2)) * x) := by
  unfold Codd
  simp only
  have hq : ((a - b) ^ 2 + (a + b) ^ 2) / 2 = a ^ 2 + b ^ 2 := by
    rw [show (a - b) ^ 2 + (a + b) ^ 2 = (a ^ 2 + b ^ 2) * 2 by ring, Int.mul_ediv_cancel _ two_ne_zero]
  by_cases h : (a + b) % 2 = 1
  · rw [if_pos ⟨by omega, h⟩, hq]
    push_cast; ring_nf
  · rw [if_neg (by omega)]
    have : chi4i (a + b) = 0 := by unfold chi4i; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; simp



/-! GAP A piece 20: summability, orbit collapse, norm grouping ⇒
Gk x = −40·Σ' n, χ₅(n)·hc(n)·e^{−2πnx}. -/

theorem gauss1_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun a : ℤ => (1 + |(a : ℝ)|) * rexp (-π * (a : ℝ) ^ 2 * t)) := by
  have h1 : Summable (fun a : ℤ => rexp (-π * (a : ℝ) ^ 2 * t)) := by
    have := (hasSum_int_evenKernel 0 ht).summable; simpa using this
  have h2 : Summable (fun a : ℤ => |(a : ℝ)| * rexp (-π * (a : ℝ) ^ 2 * t)) := by
    have := summable_abs_iff.2 (hasSum_int_oddKernel 0 ht).summable
    refine this.congr (fun a => ?_)
    simp [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (h1.add h2).congr (fun a => ?_)
  ring

theorem gauss_abs_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun v : ℤ × ℤ => ((|v.1| + |v.2| : ℤ) : ℝ) * rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * t)) := by
  have hu := gauss1_summable ht
  have hp : Summable (fun v : ℤ × ℤ => ((1 + |(v.1 : ℝ)|) * rexp (-π * (v.1 : ℝ) ^ 2 * t)) *
      ((1 + |(v.2 : ℝ)|) * rexp (-π * (v.2 : ℝ) ^ 2 * t))) :=
    Summable.mul_of_nonneg hu hu (fun a => by positivity) (fun a => by positivity)
  refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) hp
  have e : rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * t) =
      rexp (-π * (v.1 : ℝ) ^ 2 * t) * rexp (-π * (v.2 : ℝ) ^ 2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have ha : (0 : ℝ) ≤ |(v.1 : ℝ)| := abs_nonneg _
  have hb : (0 : ℝ) ≤ |(v.2 : ℝ)| := abs_nonneg _
  have hc : (((|v.1| + |v.2| : ℤ)) : ℝ) ≤ (1 + |(v.1 : ℝ)|) * (1 + |(v.2 : ℝ)|) := by
    push_cast; nlinarith
  have hx := Real.exp_pos (-π * (v.1 : ℝ) ^ 2 * t)
  have hy := Real.exp_pos (-π * (v.2 : ℝ) ^ 2 * t)
  calc (((|v.1| + |v.2| : ℤ)) : ℝ) * (rexp (-π * (v.1 : ℝ) ^ 2 * t) * rexp (-π * (v.2 : ℝ) ^ 2 * t))
      ≤ ((1 + |(v.1 : ℝ)|) * (1 + |(v.2 : ℝ)|)) * (rexp (-π * (v.1 : ℝ) ^ 2 * t) * rexp (-π * (v.2 : ℝ) ^ 2 * t)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem chi5i_abs (n : ℤ) : |(chi5i n : ℝ)| ≤ 1 := by
  unfold chi5i; split_ifs <;> norm_num

#print axioms gauss_abs_summable
