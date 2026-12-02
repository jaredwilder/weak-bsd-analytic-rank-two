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

def chi4z (n : ℤ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

def hw (v : ℤ × ℤ) : ℤ := (v.1 + v.2) * chi4z (v.1 + v.2)

def r1e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun v => (-v.2, v.1), fun v => (v.2, -v.1), fun v => by simp, fun v => by simp⟩
def r2e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun v => (-v.1, -v.2), fun v => (-v.1, -v.2), fun v => by simp, fun v => by simp⟩
def r3e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun v => (v.2, -v.1), fun v => (-v.2, v.1), fun v => by simp, fun v => by simp⟩

theorem orbit_weight (x y : ℤ) (h : Normd x y) :
    hw (x, y) + hw (-y, x) + hw (-x, -y) + hw (y, -x) = 4 * x := by
  unfold Normd at h
  unfold hw chi4z
  simp only
  split_ifs <;> omega

theorem hw_bound (v : ℤ × ℤ) : |(hw v : ℝ)| ≤ (|v.1| + |v.2| : ℤ) := by
  unfold hw chi4z
  split_ifs <;> push_cast <;> simp only [mul_one, mul_neg, mul_zero, abs_neg, abs_zero] <;>
    first | positivity | (rw [abs_le]; constructor <;> cases abs_cases (v.1 : ℝ) <;> cases abs_cases (v.2 : ℝ) <;> linarith)

/-- pointwise: each odd point is exactly one rotation of a Normd point -/
theorem orbit_split (g : ℤ × ℤ → ℂ) (v : ℤ × ℤ) :
    (hw v : ℂ) * g v =
      (if Normd v.1 v.2 then (hw v : ℂ) * g v else 0) +
      (if Normd v.2 (-v.1) then (hw v : ℂ) * g v else 0) +
      (if Normd (-v.1) (-v.2) then (hw v : ℂ) * g v else 0) +
      (if Normd (-v.2) v.1 then (hw v : ℂ) * g v else 0) := by
  obtain ⟨a, b⟩ := v
  simp only
  by_cases hp : (a + b) % 2 = 1
  · have e := exists_normalized_rotation a b hp
    have u := normalized_rotation_unique a b
    rcases e with h | h | h | h
    · have n2 : ¬ Normd b (-a) := by unfold Normd at *; omega
      have n3 : ¬ Normd (-a) (-b) := by unfold Normd at *; omega
      have n4 : ¬ Normd (-b) a := by unfold Normd at *; omega
      rw [if_pos h, if_neg n2, if_neg n3, if_neg n4]; ring
    · have n1 : ¬ Normd a b := by unfold Normd at *; omega
      have n2 : ¬ Normd b (-a) := by unfold Normd at *; omega
      have n3 : ¬ Normd (-a) (-b) := by unfold Normd at *; omega
      rw [if_neg n1, if_neg n2, if_neg n3, if_pos h]; ring
    · have n1 : ¬ Normd a b := by unfold Normd at *; omega
      have n2 : ¬ Normd b (-a) := by unfold Normd at *; omega
      have n4 : ¬ Normd (-b) a := by unfold Normd at *; omega
      rw [if_neg n1, if_neg n2, if_pos h, if_neg n4]; ring
    · have n1 : ¬ Normd a b := by unfold Normd at *; omega
      have n3 : ¬ Normd (-a) (-b) := by unfold Normd at *; omega
      have n4 : ¬ Normd (-b) a := by unfold Normd at *; omega
      rw [if_neg n1, if_pos h, if_neg n3, if_neg n4]; ring
  · have : hw (a, b) = 0 := by unfold hw chi4z; rw [if_neg (by simp only; omega), if_neg (by simp only; omega)]; ring
    rw [this]; simp



/-! GAP A piece 14: the orbit identity summed over the whole lattice. -/
theorem piece_summable (g : ℤ × ℤ → ℂ) (hS : Summable (fun v : ℤ × ℤ => ((|v.1| + |v.2| : ℤ) : ℝ) * ‖g v‖))
    (c : ℤ × ℤ → Prop) [DecidablePred c] :
    Summable (fun v : ℤ × ℤ => if c v then (hw v : ℂ) * g v else 0) := by
  refine Summable.of_norm_bounded hS (fun v => ?_)
  split_ifs
  · rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right (hw_bound v) (norm_nonneg _)
  · simp only [norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)

theorem orbit_tsum (g : ℤ × ℤ → ℂ) (hg : ∀ v : ℤ × ℤ, g (-v.2, v.1) = g v)
    (hS : Summable (fun v : ℤ × ℤ => ((|v.1| + |v.2| : ℤ) : ℝ) * ‖g v‖)) :
    ∑' v : ℤ × ℤ, (hw v : ℂ) * g v = 4 * ∑' v : ℤ × ℤ, (if Normd v.1 v.2 then (v.1 : ℂ) * g v else 0) := by
  have g2 : ∀ v : ℤ × ℤ, g (-v.1, -v.2) = g v := by
    intro v; have := hg (-v.2, v.1); simp only [neg_neg] at this; rw [this, hg]
  have g3 : ∀ v : ℤ × ℤ, g (v.2, -v.1) = g v := by
    intro v; have := g2 (-v.2, v.1); simp only [neg_neg] at this; rw [this, hg]
  have s1 := piece_summable g hS (fun v => Normd v.1 v.2)
  have s2 := piece_summable g hS (fun v => Normd v.2 (-v.1))
  have s3 := piece_summable g hS (fun v => Normd (-v.1) (-v.2))
  have s4 := piece_summable g hS (fun v => Normd (-v.2) v.1)
  rw [tsum_congr (orbit_split g), Summable.tsum_add ((s1.add s2).add s3) s4, Summable.tsum_add (s1.add s2) s3, Summable.tsum_add s1 s2]
  rw [← Equiv.tsum_eq r1e (fun v => if Normd v.2 (-v.1) then (hw v : ℂ) * g v else 0),
      ← Equiv.tsum_eq r2e (fun v => if Normd (-v.1) (-v.2) then (hw v : ℂ) * g v else 0),
      ← Equiv.tsum_eq r3e (fun v => if Normd (-v.2) v.1 then (hw v : ℂ) * g v else 0)]
  simp only [r1e, r2e, r3e, Equiv.coe_fn_mk, neg_neg]
  -- each rotated piece is Σ' [Normd w] hw(rot w) g w
  have q : ∀ (f : ℤ × ℤ → ℤ × ℤ) (hf : ∀ w, g (f w) = g w),
      (fun w : ℤ × ℤ => if Normd w.1 w.2 then (hw (f w) : ℂ) * g (f w) else 0) =
      (fun w : ℤ × ℤ => if Normd w.1 w.2 then (hw (f w) : ℂ) * g w else 0) := by
    intro f hf; funext w; rw [hf]
  have e2 := q (fun w => (-w.2, w.1)) hg
  have e3 := q (fun w => (-w.1, -w.2)) g2
  have e4 := q (fun w => (w.2, -w.1)) g3
  try simp only at e2 e3 e4
  rw [e2, e3, e4]
  have t1 : Summable (fun w : ℤ × ℤ => if Normd w.1 w.2 then (hw w : ℂ) * g w else 0) := s1
  have bnd : ∀ (f : ℤ × ℤ → ℤ × ℤ), (∀ w, |(hw (f w) : ℝ)| ≤ ((|w.1| + |w.2| : ℤ) : ℝ)) →
      Summable (fun w : ℤ × ℤ => if Normd w.1 w.2 then (hw (f w) : ℂ) * g w else 0) := by
    intro f hb
    refine Summable.of_norm_bounded hS (fun w => ?_)
    split_ifs
    · rw [norm_mul, Complex.norm_intCast]; exact mul_le_mul_of_nonneg_right (hb w) (norm_nonneg _)
    · simp only [norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
  have b2 := bnd (fun w => (-w.2, w.1)) (fun w => by
    have := hw_bound (-w.2, w.1); simp only [abs_neg] at this; push_cast at this ⊢; linarith [abs_nonneg (w.1 : ℝ)])
  have b3 := bnd (fun w => (-w.1, -w.2)) (fun w => by
    have := hw_bound (-w.1, -w.2); simp only [abs_neg] at this; push_cast at this ⊢; linarith)
  have b4 := bnd (fun w => (w.2, -w.1)) (fun w => by
    have := hw_bound (w.2, -w.1); simp only [abs_neg] at this; push_cast at this ⊢; linarith [abs_nonneg (w.1 : ℝ)])
  try simp only at b2 b3 b4
  rw [← Summable.tsum_add t1 b2, ← Summable.tsum_add (t1.add b2) b3, ← Summable.tsum_add ((t1.add b2).add b3) b4, ← tsum_mul_left]
  refine tsum_congr (fun w => ?_)
  obtain ⟨x, y⟩ := w
  try simp only
  split_ifs with h
  · have := orbit_weight x y h
    have hc : ((hw (x, y) : ℂ) + (hw (-y, x) : ℂ) + (hw (-x, -y) : ℂ) + (hw (y, -x) : ℂ)) = 4 * (x : ℂ) := by
      exact_mod_cast this
    linear_combination g (x, y) * hc
  · simp



/-! GAP A piece 21: Gk_qseries — Gk x = −40·Σ' n, χ₅(n)·hc(n)·e^{−2πnx}. -/

theorem Ceven_summable {x : ℝ} (hx : 0 < x) : Summable (Ceven x) := by
  refine Summable.of_norm_bounded ((gauss_abs_summable hx).mul_left 10) (fun v => ?_)
  unfold Ceven
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hc := chi5i_abs ((v.1 ^ 2 + v.2 ^ 2) / 2)
    have hk : |((10 * v.2 * chi5i ((v.1 ^ 2 + v.2 ^ 2) / 2) * (-1) ^ ((v.2 % 20).toNat / 2) : ℤ) : ℝ)| ≤
        10 * ((|v.1| + |v.2| : ℤ) : ℝ) := by
      push_cast
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      have h1 := abs_nonneg (v.1 : ℝ)
      have h2 := abs_nonneg (v.2 : ℝ)
      have h3 : |(10 : ℝ)| = 10 := by norm_num
      rw [h3]
      nlinarith [abs_nonneg ((chi5i ((v.1 ^ 2 + v.2 ^ 2) / 2) : ℤ) : ℝ)]
    have he := Real.exp_pos (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * x)
    calc _ ≤ 10 * ((|v.1| + |v.2| : ℤ) : ℝ) * rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * x) :=
          mul_le_mul_of_nonneg_right hk he.le
      _ = _ := by ring
  · simp only [norm_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.exp_pos _).le)

theorem chi4_same : chi4z = chi4i := by funext n; rfl

theorem hcS_fiber (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), (if Normd b.1.1 b.1.2 then ((b.1.1 : ℤ) : ℂ) else 0) = (hc n : ℂ) := by
  rw [tsum_subtype (latN ⁻¹' {n}) (fun b : ℤ × ℤ => if Normd b.1 b.2 then ((b.1 : ℤ) : ℂ) else 0)]
  rw [tsum_eq_sum (s := hcS n)]
  · rw [hc_def, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [mem_hcS] at hb
    have hin : b ∈ latN ⁻¹' {n} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
    rw [Set.indicator_of_mem hin, if_pos hb.2]
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin, if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem normd_group (w : ℕ → ℂ)
    (hs : Summable (fun v : ℤ × ℤ => if Normd v.1 v.2 then (v.1 : ℂ) * w (latN v) else 0)) :
    ∑' v : ℤ × ℤ, (if Normd v.1 v.2 then (v.1 : ℂ) * w (latN v) else 0) = ∑' n : ℕ, (hc n : ℂ) * w n := by
  have h := hs.hasSum.tsum_fiberwise latN
  have hfib : ∀ n : ℕ, ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)),
      (if Normd b.1.1 b.1.2 then (b.1.1 : ℂ) * w (latN b.1) else 0) = (hc n : ℂ) * w n := by
    intro n
    have : ∀ b : (latN ⁻¹' {n} : Set (ℤ × ℤ)),
        (if Normd b.1.1 b.1.2 then (b.1.1 : ℂ) * w (latN b.1) else 0) =
          (if Normd b.1.1 b.1.2 then ((b.1.1 : ℤ) : ℂ) else 0) * w n := by
      rintro ⟨b, hb⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hb
      simp only [hb]; split_ifs <;> simp
    rw [tsum_congr this, tsum_mul_right, hcS_fiber]
  simp only [hfib] at h
  exact h.tsum_eq.symm

theorem latN_cast (v : ℤ × ℤ) : ((latN v : ℕ) : ℤ) = v.1 ^ 2 + v.2 ^ 2 := by
  unfold latN; rw [Int.toNat_of_nonneg (by positivity)]

theorem Gk_qseries {x : ℝ} (hx : 0 < x) (hSD : ∀ r1 r2 : ℕ, r1 < 20 → r2 < 20 → SD r1 r2 = R r1 r2) :
    Gk x = -40 * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) := by
  set w : ℕ → ℂ := fun n => ((chi5i n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) with hw'
  set g : ℤ × ℤ → ℂ := fun v => w (latN v) with hg'
  have hgv : ∀ v : ℤ × ℤ, g v = ((chi5i (v.1 ^ 2 + v.2 ^ 2) : ℤ) : ℂ) * rexp (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x) := by
    intro v; simp only [hg', hw']
    rw [latN_cast]
    congr 2
    have : ((latN v : ℕ) : ℝ) = (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 := by exact_mod_cast latN_cast v
    rw [this]; ring
  have hrot : ∀ v : ℤ × ℤ, g (-v.2, v.1) = g v := by
    intro v; rw [hgv, hgv]; simp only [Int.cast_neg, neg_sq]; ring_nf
  have hS : Summable (fun v : ℤ × ℤ => ((|v.1| + |v.2| : ℤ) : ℝ) * ‖g v‖) := by
    refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) (gauss_abs_summable (t := 2 * x) (by linarith))
    rw [hgv, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hc := chi5i_abs (v.1 ^ 2 + v.2 ^ 2)
    have he := Real.exp_pos (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x)
    have hle : |((chi5i (v.1 ^ 2 + v.2 ^ 2) : ℤ) : ℝ)| * rexp (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x) ≤
        rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * (2 * x)) := by
      rw [show -π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * (2 * x) = -π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x by ring]
      nlinarith
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [Gk_eq_odd_tsum hx hSD (Ceven_summable hx), Codd_reindex]
  have hpt : ∀ ab : ℤ × ℤ, Codd x (ab.1 - ab.2, ab.1 + ab.2) = (-10 : ℂ) * ((hw ab : ℂ) * g ab) := by
    intro ab
    rw [Codd_at, hgv]
    unfold hw; rw [chi4_same]
    push_cast; ring
  rw [tsum_congr hpt, tsum_mul_left, orbit_tsum g hrot hS]
  have hs2 : Summable (fun v : ℤ × ℤ => if Normd v.1 v.2 then (v.1 : ℂ) * w (latN v) else 0) := by
    refine Summable.of_norm_bounded (hS.mul_left 1) (fun v => ?_)
    split_ifs
    · rw [norm_mul, Complex.norm_intCast]
      have : |(v.1 : ℝ)| ≤ ((|v.1| + |v.2| : ℤ) : ℝ) := by push_cast; linarith [abs_nonneg (v.2 : ℝ)]
      simp only [hg'] at *
      nlinarith [norm_nonneg (w (latN v))]
    · simp only [norm_zero]; positivity
  rw [normd_group w hs2]
  simp only [hw']
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  congr 1; funext n; push_cast; ring

theorem ζ20_pow_ten : ζ20 ^ 10 = -1 := by
  rw [ζ20_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 10 / 20 = Real.pi * I by ring, Complex.exp_pi_mul_I]

theorem ζ20_sq_add_one_ne : ζ20 ^ 2 + 1 ≠ 0 := by
  rw [ζ20_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 2 / 20 = ((Real.pi / 5 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, Complex.zero_im] at him
  have : 0 < Real.sin (Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

theorem ζ20_phi : ζ20 ^ 8 - ζ20 ^ 6 + ζ20 ^ 4 - ζ20 ^ 2 + 1 = 0 := by
  have h : (ζ20 ^ 2 + 1) * (ζ20 ^ 8 - ζ20 ^ 6 + ζ20 ^ 4 - ζ20 ^ 2 + 1) = 0 := by
    have : (ζ20 ^ 2 + 1) * (ζ20 ^ 8 - ζ20 ^ 6 + ζ20 ^ 4 - ζ20 ^ 2 + 1) = ζ20 ^ 10 + 1 := by ring
    rw [this, ζ20_pow_ten]; ring
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd h1 ζ20_sq_add_one_ne
  · exact h1

set_option maxHeartbeats 0 in
theorem S_all (r1 r2 : ℕ) (h1 : r1 < 20) (h2 : r2 < 20) : SD r1 r2 = R r1 r2 := by
  have hΦ := ζ20_phi
  interval_cases r1 <;> interval_cases r2
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ

theorem Gk_qseries_final {x : ℝ} (hx : 0 < x) :
    Gk x = -40 * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) :=
  Gk_qseries hx (fun r1 r2 h1 h2 => S_all r1 r2 h1 h2)



/-! GAP A piece 23: THE E5 KERNEL FUNCTIONAL EQUATION. Fk (the f-side, evenKernel·oddKernel) satisfies
Fk(1/x) = x²·Gk(x) blockwise (cmFEPair FE), and with the F-side q-series (peer: F5_qseries_x at 800x)
Fk(1/x) = −(800x²)·Fk(800x). -/

noncomputable def Fk (x : ℝ) : ℂ :=
  (T.map (fun t => (t.1 : ℂ) * ((evenKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x *
    oddKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x : ℝ) : ℂ))).sum

theorem Fk_inv {x : ℝ} (hx : 0 < x) : Fk (1 / x) = ((x ^ (2 : ℝ) : ℝ) : ℂ) * Gk x := by
  unfold Fk Gk
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  have h := (cmFEPair ((((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ)) : UnitAddCircle)
    ((((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ)) : UnitAddCircle)).h_feq x hx
  simp only [cmFEPair, one_mul, smul_eq_mul] at h
  rw [h]; ring

/-- THE KERNEL FE, from the two q-series. -/
theorem Fk_FE (hF : ∀ x : ℝ, 0 < x → Fk (800 * x) = (1 / 20) * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)))
    (hG : ∀ x : ℝ, 0 < x → Gk x = -40 * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)))
    {x : ℝ} (hx : 0 < x) : Fk (1 / x) = -(800 * ((x : ℂ) ^ 2)) * Fk (800 * x) := by
  rw [Fk_inv hx, hG x hx, hF x hx]
  have : ((x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by
    rw [Real.rpow_two]; push_cast; ring
  rw [this]; ring



/-! GAP A piece 24: the f-side block at 800x as a lattice sum over its mod-20 residue class. -/

theorem blk_hasSum (p q : ℕ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun mn : ℤ × ℤ => ((((20 * mn.2 + q : ℤ) : ℝ) / 20 *
        rexp (-(2 * π * ((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2) * x)) : ℝ) : ℂ))
      (((evenKernel ((((p : ℤ) : ℝ) / 20 : ℝ)) (800 * x) * oddKernel ((((q : ℤ) : ℝ) / 20 : ℝ)) (800 * x) : ℝ) : ℂ)) := by
  have h := theta_product_hasSum ((((p : ℤ) : ℝ) / 20)) ((((q : ℤ) : ℝ) / 20)) (t := 800 * x) (by positivity)
  have h' := Complex.ofRealCLM.hasSum h
  refine h'.congr_fun ?_
  intro mn
  simp only [Complex.ofRealCLM_apply]
  congr 1
  have e1 : ((mn.2 : ℝ) + ((q : ℤ) : ℝ) / 20) = (((20 * mn.2 + q : ℤ) : ℝ)) / 20 := by push_cast; ring
  have e2 : ((mn.1 : ℝ) + ((p : ℤ) : ℝ) / 20) = (((20 * mn.1 + p : ℤ) : ℝ)) / 20 := by push_cast; ring
  rw [e1, e2]
  rw [show rexp (-(2 * π * ((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2) * x)) =
      rexp (-π * ((((20 * mn.1 + p : ℤ) : ℝ)) / 20) ^ 2 * (800 * x)) *
        rexp (-π * ((((20 * mn.2 + q : ℤ) : ℝ)) / 20) ^ 2 * (800 * x)) by
    rw [← Real.exp_add]; congr 1; ring]
  ring

/-- the residue-class indicator form -/
theorem blk_class_hasSum (p q : ℕ) (hp : p < 20) (hq : q < 20) {x : ℝ} (hx : 0 < x) :
    HasSum (fun XY : ℤ × ℤ => if XY.1 % 20 = q ∧ XY.2 % 20 = p then
        ((((XY.1 : ℝ) / 20 * rexp (-(2 * π * ((XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2) * x))) : ℝ) : ℂ) else 0)
      (((evenKernel ((((p : ℤ) : ℝ) / 20 : ℝ)) (800 * x) * oddKernel ((((q : ℤ) : ℝ) / 20 : ℝ)) (800 * x) : ℝ) : ℂ)) := by
  let φ : ℤ × ℤ → ℤ × ℤ := fun mn => (20 * mn.2 + q, 20 * mn.1 + p)
  have hφ : Function.Injective φ := by
    intro a b h; simp only [φ, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  rw [← hφ.hasSum_iff]
  · refine (blk_hasSum p q hx).congr_fun ?_
    intro mn
    simp only [φ, Function.comp]
    rw [if_pos (by constructor <;> omega)]
    try (push_cast; try ring_nf)
  · intro XY hXY
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hXY
    exact ⟨((XY.2 - p) / 20, (XY.1 - q) / 20), by simp only [φ]; exact Prod.ext (by omega) (by omega)⟩

def chi5n (n : ℕ) : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1

theorem T_residue : ∀ r1 < 20, ∀ r2 < 20,
    (T.map (fun t => if r1 = t.2.2 ∧ r2 = t.2.1 then t.1 else 0)).sum =
      (if r1 % 2 = 1 ∧ r2 % 2 = 0 ∧ (r1 + r2) % 4 = 1 then chi5n (r1 ^ 2 + r2 ^ 2) else 0) := by
  decide



/-! GAP A piece 26: the f-side q-series Fk(800x) = (1/20)·Σ' n, χ₅(n)·hc(n)·e^{−2πnx}. -/

theorem T_bounds : ∀ t ∈ T, t.2.1 < 20 ∧ t.2.2 < 20 := by decide

theorem chi5_sq_congr (X Y : ℤ) :
    chi5i (X ^ 2 + Y ^ 2) = chi5n ((X % 20).toNat ^ 2 + (Y % 20).toNat ^ 2) := by
  have ha : 0 ≤ X % 20 := Int.emod_nonneg X (by norm_num)
  have hb : 0 ≤ Y % 20 := Int.emod_nonneg Y (by norm_num)
  have hX : X = 20 * (X / 20) + X % 20 := by omega
  have hY : Y = 20 * (Y / 20) + Y % 20 := by omega
  set a := X % 20
  set b := Y % 20
  set q := X / 20
  set q' := Y / 20
  have hsq : X ^ 2 + Y ^ 2 = (a ^ 2 + b ^ 2) + 5 * (8 * (q * a + q' * b) + 80 * (q ^ 2 + q' ^ 2)) := by
    rw [hX, hY]; ring
  unfold chi5i chi5n
  have hcast : (((a.toNat ^ 2 + b.toNat ^ 2 : ℕ)) : ℤ) = a ^ 2 + b ^ 2 := by
    push_cast [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]; rfl
  have h5 : (X ^ 2 + Y ^ 2) % 5 = (((a.toNat ^ 2 + b.toNat ^ 2 : ℕ) % 5 : ℕ) : ℤ) := by
    rw [hsq, Int.natCast_mod, hcast]; omega
  rw [h5]
  generalize ((a.toNat ^ 2 + b.toNat ^ 2) % 5) = k
  have : k % 5 = k ∨ True := Or.inr trivial
  split_ifs <;> first | rfl | omega

theorem Fterm_eq (X Y : ℤ) (v : ℂ) :
    (T.map (fun t => (t.1 : ℂ) * (if X % 20 = ((t.2.2 : ℕ) : ℤ) ∧ Y % 20 = ((t.2.1 : ℕ) : ℤ) then v else 0))).sum =
      if Normd X Y then ((chi5i (X ^ 2 + Y ^ 2) : ℤ) : ℂ) * v else 0 := by
  have ha : 0 ≤ X % 20 := Int.emod_nonneg X (by norm_num)
  have hb : 0 ≤ Y % 20 := Int.emod_nonneg Y (by norm_num)
  set r1 := (X % 20).toNat with hr1
  set r2 := (Y % 20).toNat with hr2
  have e1 : X % 20 = (r1 : ℤ) := by rw [hr1, Int.toNat_of_nonneg ha]
  have e2 : Y % 20 = (r2 : ℤ) := by rw [hr2, Int.toNat_of_nonneg hb]
  have key := T_residue r1 (by omega) r2 (by omega)
  have hmap : (T.map (fun t => (t.1 : ℂ) * (if X % 20 = ((t.2.2 : ℕ) : ℤ) ∧ Y % 20 = ((t.2.1 : ℕ) : ℤ) then v else 0))) =
      T.map (fun t => (((if r1 = t.2.2 ∧ r2 = t.2.1 then t.1 else 0 : ℤ)) : ℂ) * v) := by
    apply List.map_congr_left
    intro t _
    rw [e1, e2]
    by_cases h : r1 = t.2.2 ∧ r2 = t.2.1
    · rw [if_pos (by exact_mod_cast h), if_pos h]
    · rw [if_neg (by intro h'; exact h ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩), if_neg h]; simp
  rw [hmap, List.sum_map_mul_right]
  have hcast : (T.map (fun t => (((if r1 = t.2.2 ∧ r2 = t.2.1 then t.1 else 0 : ℤ)) : ℂ))).sum =
      (((T.map (fun t => if r1 = t.2.2 ∧ r2 = t.2.1 then t.1 else 0)).sum : ℤ) : ℂ) := by
    rw [Int.cast_list_sum, List.map_map]; rfl
  rw [hcast, key, chi5_sq_congr]
  have hN : Normd X Y ↔ (r1 % 2 = 1 ∧ r2 % 2 = 0 ∧ (r1 + r2) % 4 = 1) := by
    unfold Normd; omega
  by_cases h : Normd X Y
  · rw [if_pos (hN.1 h), if_pos h]
  · rw [if_neg (fun h' => h (hN.2 h')), if_neg h]; simp



/-! GAP A piece 27: Fk(800x) = (1/20)·Σ' n, χ₅(n)·hc(n)·e^{−2πnx}, and THE KERNEL FE, unconditional. -/

theorem Fk_qseries {x : ℝ} (hx : 0 < x) :
    Fk (800 * x) = (1 / 20) * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) := by
  set v : ℤ × ℤ → ℂ := fun XY => ((((XY.1 : ℝ) / 20 * rexp (-(2 * π * ((XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2) * x))) : ℝ) : ℂ)
    with hv
  have H := hasSum_list_map T
    (fun t (XY : ℤ × ℤ) => (t.1 : ℂ) * (if XY.1 % 20 = ((t.2.2 : ℕ) : ℤ) ∧ XY.2 % 20 = ((t.2.1 : ℕ) : ℤ) then v XY else 0))
    (fun t => (t.1 : ℂ) * ((evenKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) (800 * x) *
      oddKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) (800 * x) : ℝ) : ℂ))
    (fun t ht => (blk_class_hasSum t.2.1 t.2.2 (T_bounds t ht).1 (T_bounds t ht).2 hx).mul_left (t.1 : ℂ))
  have H2 : HasSum (fun XY : ℤ × ℤ => if Normd XY.1 XY.2 then (XY.1 : ℂ) * ((chi5i (XY.1 ^ 2 + XY.2 ^ 2) : ℤ) : ℂ) *
      (((1 / 20 : ℝ) * rexp (-(2 * π * ((XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2) * x)) : ℝ) : ℂ) else 0) (Fk (800 * x)) := by
    refine H.congr_fun ?_
    intro XY
    rw [Fterm_eq]
    split_ifs
    · simp only [hv]; push_cast; ring
    · rfl
  set w : ℕ → ℂ := fun n => ((chi5i n : ℤ) : ℂ) * (((1 / 20 : ℝ) * rexp (-(2 * π * n * x)) : ℝ) : ℂ) with hw
  have hpt : ∀ XY : ℤ × ℤ, (if Normd XY.1 XY.2 then (XY.1 : ℂ) * ((chi5i (XY.1 ^ 2 + XY.2 ^ 2) : ℤ) : ℂ) *
      (((1 / 20 : ℝ) * rexp (-(2 * π * ((XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2) * x)) : ℝ) : ℂ) else 0) =
      (if Normd XY.1 XY.2 then (XY.1 : ℂ) * w (latN XY) else 0) := by
    intro XY
    split_ifs
    · simp only [hw]
      rw [latN_cast]
      have : ((latN XY : ℕ) : ℝ) = (XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2 := by exact_mod_cast latN_cast XY
      rw [this]; ring
    · rfl
  have H3 := H2.congr_fun (fun XY => (hpt XY).symm)
  rw [← H3.tsum_eq, normd_group w H3.summable]
  simp only [hw]
  rw [← tsum_mul_left]
  congr 1; funext n; push_cast; ring

/-- THE E5 KERNEL FUNCTIONAL EQUATION (ε = −1, level 800), sorry-free. -/
theorem E5_kernel_FE {x : ℝ} (hx : 0 < x) : Fk (1 / x) = -(800 * ((x : ℂ) ^ 2)) * Fk (800 * x) :=
  Fk_FE (fun y hy => Fk_qseries hy) (fun y hy => Gk_qseries_final hy) hx

#print axioms E5_kernel_FE
#print axioms Gk_qseries_final
#print axioms Fk_qseries
