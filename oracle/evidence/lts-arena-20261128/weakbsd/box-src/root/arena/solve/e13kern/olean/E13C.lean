import E13B



open IsDedekindDomain WithZero IsDiscreteValuationRing



set_option linter.style.longLine false

set_option linter.unusedVariables false

set_option maxHeartbeats 1000000

set_option maxRecDepth 200000



open E13T



namespace E13K

open HurwitzZeta Real Complex



noncomputable def ζ52 : ℂ := cexp (2 * Real.pi * I / 52)

theorem ζ52_pow (k : ℕ) : ζ52 ^ k = cexp (2 * Real.pi * I * k / 52) := by
  unfold ζ52; rw [← Complex.exp_nat_mul]; congr 1; ring

theorem expζ (k : ℤ) : cexp (2 * Real.pi * I * k / 52) = ζ52 ^ ((k % 52).toNat) := by
  have hk : k = 52 * (k / 52) + k % 52 := by omega
  have h0 : 0 ≤ k % 52 := Int.emod_nonneg k (by norm_num)
  rw [ζ52_pow]
  have : ((((k % 52).toNat : ℕ) : ℤ) : ℂ) = ((k % 52 : ℤ) : ℂ) := by rw [Int.toNat_of_nonneg h0]
  have e : 2 * (Real.pi : ℂ) * I * (k : ℂ) / 52 =
      ((k / 52 : ℤ) : ℂ) * (2 * Real.pi * I) + 2 * Real.pi * I * ((k % 52 : ℤ) : ℂ) / 52 := by
    conv_lhs => rw [hk]
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  congr 1
  rw [← this]; push_cast; ring


theorem dual_term (p q m n : ℤ) (x : ℝ) :
    (cexp (2 * π * I * ((p : ℝ) / 52 : ℝ) * m) * rexp (-π * m ^ 2 * x)) *
      (-I * n * cexp (2 * π * I * ((q : ℝ) / 52 : ℝ) * n) * rexp (-π * n ^ 2 * x)) =
    -I * n * ζ52 ^ (((p * m + q * n) % 52).toNat) * rexp (-π * (m ^ 2 + n ^ 2) * x) := by
  rw [← expζ]
  have e1 : cexp (2 * π * I * ((p : ℝ) / 52 : ℝ) * m) * cexp (2 * π * I * ((q : ℝ) / 52 : ℝ) * n) =
      cexp (2 * π * I * ((p * m + q * n : ℤ) : ℂ) / 52) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : (rexp (-π * m ^ 2 * x) : ℂ) * (rexp (-π * n ^ 2 * x) : ℂ) = (rexp (-π * (m ^ 2 + n ^ 2) * x) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  rw [← e1, ← e2]
  ring

theorem zeta_exp_congr (p q : ℕ) (m n : ℤ) :
    ζ52 ^ ((((p : ℤ) * m + (q : ℤ) * n) % 52).toNat) =
      ζ52 ^ ((p * (m % 52).toNat + q * (n % 52).toNat) % 52) := by
  have hm : 0 ≤ m % 52 := Int.emod_nonneg m (by norm_num)
  have hn : 0 ≤ n % 52 := Int.emod_nonneg n (by norm_num)
  congr 1
  have h1 : ((p : ℤ) * m + (q : ℤ) * n) % 52 = ((p : ℤ) * (m % 52) + (q : ℤ) * (n % 52)) % 52 := by
    have : (p : ℤ) * m + (q : ℤ) * n ≡ (p : ℤ) * (m % 52) + (q : ℤ) * (n % 52) [ZMOD 52] :=
      Int.ModEq.add (Int.ModEq.mul_left _ (Int.mod_modEq m 52).symm)
        (Int.ModEq.mul_left _ (Int.mod_modEq n 52).symm)
    exact this
  rw [h1]
  have h2 : (p : ℤ) * (m % 52) + (q : ℤ) * (n % 52) = (((p * (m % 52).toNat + q * (n % 52).toNat) : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hn]
  rw [h2]; omega
  

/-! E13K new piece 1: the dual kernel Gk as the 338-class Finset block sum, and its lattice HasSum with
coefficient −i·n·SD(m mod 52, n mod 52). -/

noncomputable def SD (r1 r2 : ℕ) : ℂ :=
  ∑ i ∈ E13L.S13, (E13L.W13 i.1 i.2 : ℂ) * ζ52 ^ ((i.2.toNat * r1 + i.1.toNat * r2) % 52)

noncomputable def Gk (x : ℝ) : ℂ :=
  ∑ i ∈ E13L.S13, (E13L.W13 i.1 i.2 : ℂ) *
    ((cosKernel (((i.2 : ℝ) / 52 : ℝ)) x * sinKernel (((i.1 : ℝ) / 52 : ℝ)) x : ℝ) : ℂ)

theorem zeta_exp_congr' (p q m n : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ζ52 ^ (((p * m + q * n) % 52).toNat) =
      ζ52 ^ ((p.toNat * (m % 52).toNat + q.toNat * (n % 52).toNat) % 52) := by
  obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨q', rfl⟩ := Int.eq_ofNat_of_zero_le hq
  simp only [Int.toNat_natCast]
  exact zeta_exp_congr p' q' m n

theorem Gk_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun mn : ℤ × ℤ => -I * mn.2 * SD (mn.1 % 52).toNat (mn.2 % 52).toNat *
      rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)) (Gk x) := by
  have H := hasSum_sum (s := E13L.S13) (fun i _ =>
    (dual_product_hasSum ((i.2 : ℝ) / 52) ((i.1 : ℝ) / 52) hx).mul_left (E13L.W13 i.1 i.2 : ℂ))
  have hG : Gk x = ∑ i ∈ E13L.S13, (E13L.W13 i.1 i.2 : ℂ) *
      ((cosKernel (((i.2 : ℝ) / 52 : ℝ)) x : ℂ) * (sinKernel (((i.1 : ℝ) / 52 : ℝ)) x : ℂ)) := by
    unfold Gk; simp only [Complex.ofReal_mul]
  rw [hG]
  have hf : (fun mn : ℤ × ℤ => -I * mn.2 * SD (mn.1 % 52).toNat (mn.2 % 52).toNat *
      rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)) = fun mn : ℤ × ℤ => ∑ i ∈ E13L.S13, (E13L.W13 i.1 i.2 : ℂ) *
      ((cexp (2 * π * I * (((i.2 : ℝ) / 52 : ℝ) : ℂ) * mn.1) * rexp (-π * mn.1 ^ 2 * x)) *
        (-I * mn.2 * cexp (2 * π * I * (((i.1 : ℝ) / 52 : ℝ) : ℂ) * mn.2) * rexp (-π * mn.2 ^ 2 * x))) := by
    funext mn
    simp only [SD, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := E13L.mem_S13.1 hi
    rw [dual_term, zeta_exp_congr' i.2 i.1 mn.1 mn.2 hi'.2.1.1 hi'.1.1]
    ring
  rw [hf]
  exact H


def chi13i (n : ℤ) : ℤ :=
  if n % 13 = 0 then 0 else if n % 13 = 1 ∨ n % 13 = 3 ∨ n % 13 = 4 ∨ n % 13 = 9 ∨ n % 13 = 10 ∨ n % 13 = 12 then 1 else -1

noncomputable def R (r1 r2 : ℕ) : ℂ :=
  if r1 % 2 = 1 ∧ r2 % 2 = 1 then ((-26 * chi4i (r2 : ℤ) * chi13i (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) : ℤ) : ℂ) * ζ52 ^ 13
  else if r1 % 2 = 0 ∧ r2 % 2 = 0 then ((-26 * chi13i (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) * (-1) ^ (r2 / 2) : ℤ) : ℂ)
  else 0

/-! GAP A piece 17: the residue formula R read back in the integers m, n (parity split). -/

theorem ζ52_thirteen' : ζ52 ^ 13 = I := by
  rw [ζ52_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 13 / 52 = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem chi13_half_congr (m n : ℤ) (hp : (m % 2 = n % 2)) :
    chi13i ((((m % 52).toNat ^ 2 + (n % 52).toNat ^ 2) / 2 : ℕ) : ℤ) = chi13i ((m ^ 2 + n ^ 2) / 2) := by
  have ha : 0 ≤ m % 52 := Int.emod_nonneg m (by norm_num)
  have hb : 0 ≤ n % 52 := Int.emod_nonneg n (by norm_num)
  set a := m % 52 with ha'
  set b := n % 52 with hb'
  have hm : m = 52 * (m / 52) + a := by omega
  have hn : n = 52 * (n / 52) + b := by omega
  set q := m / 52
  set q' := n / 52
  have hcast : ((((a.toNat ^ 2 + b.toNat ^ 2) / 2 : ℕ)) : ℤ) = (a ^ 2 + b ^ 2) / 2 := by
    push_cast [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]; rfl
  rw [hcast]
  have hsq : m ^ 2 + n ^ 2 = (a ^ 2 + b ^ 2) + (52 * (q * a + q' * b + 26 * q ^ 2 + 26 * q' ^ 2)) * 2 := by
    rw [hm, hn]; ring
  rw [hsq, Int.add_mul_ediv_right _ _ two_ne_zero]
  unfold chi13i
  have : ((a ^ 2 + b ^ 2) / 2 + 52 * (q * a + q' * b + 26 * q ^ 2 + 26 * q' ^ 2)) % 13 = ((a ^ 2 + b ^ 2) / 2) % 13 := by omega
  rw [this]

theorem R_eq (m n : ℤ) :
    -I * (n : ℂ) * R (m % 52).toNat (n % 52).toNat =
      (if m % 2 = 1 ∧ n % 2 = 1 then ((-26 * n * chi4i n * chi13i ((m ^ 2 + n ^ 2) / 2) : ℤ) : ℂ) else 0) +
      (if m % 2 = 0 ∧ n % 2 = 0 then ((26 * n * chi13i ((m ^ 2 + n ^ 2) / 2) * (-1) ^ ((n % 52).toNat / 2) : ℤ) : ℂ) * I else 0) := by
  have ha : 0 ≤ m % 52 := Int.emod_nonneg m (by norm_num)
  have hb : 0 ≤ n % 52 := Int.emod_nonneg n (by norm_num)
  have p1 : ((m % 52).toNat % 2 = 1 ↔ m % 2 = 1) := by omega
  have p2 : ((n % 52).toNat % 2 = 1 ↔ n % 2 = 1) := by omega
  have p3 : ((m % 52).toNat % 2 = 0 ↔ m % 2 = 0) := by omega
  have p4 : ((n % 52).toNat % 2 = 0 ↔ n % 2 = 0) := by omega
  have c4 : chi4i (((n % 52).toNat : ℕ) : ℤ) = chi4i n := by
    unfold chi4i; rw [Int.toNat_of_nonneg hb]
    have : n % 52 % 4 = n % 4 := by omega
    rw [this]
  unfold R
  by_cases ho : m % 2 = 1 ∧ n % 2 = 1
  · rw [if_pos (by rw [p1, p2]; exact ho), if_pos ho, if_neg (by omega), c4,
      chi13_half_congr m n (by omega), ζ52_thirteen']
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [if_neg (by rw [p1, p2]; exact ho), if_neg ho]
    by_cases he : m % 2 = 0 ∧ n % 2 = 0
    · rw [if_pos (by rw [p3, p4]; exact he), if_pos he, chi13_half_congr m n (by omega)]
      push_cast; ring
    · rw [if_neg (by rw [p3, p4]; exact he), if_neg he]; ring



/-! GAP A piece 18: the even/even half of the dual coefficient sums to ZERO (odd under n ↦ −n). -/

noncomputable def Ceven (x : ℝ) (mn : ℤ × ℤ) : ℂ :=
  if mn.1 % 2 = 0 ∧ mn.2 % 2 = 0 then
    ((26 * mn.2 * chi13i ((mn.1 ^ 2 + mn.2 ^ 2) / 2) * (-1) ^ ((mn.2 % 52).toNat / 2) : ℤ) : ℂ) * I *
      rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)
  else 0

theorem negpow_congr (n : ℤ) (hn : n % 2 = 0) :
    ((-1 : ℤ) ^ (((-n) % 52).toNat / 2)) = (-1) ^ ((n % 52).toNat / 2) := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (n % 52).toNat / 2)]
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
(a, b) ↦ (a − b, a + b) is −26·Σ hw(a,b)·χ₅(a²+b²)·e^{−2π(a²+b²)x}. -/

noncomputable def Codd (x : ℝ) (mn : ℤ × ℤ) : ℂ :=
  if mn.1 % 2 = 1 ∧ mn.2 % 2 = 1 then
    ((-26 * mn.2 * chi4i mn.2 * chi13i ((mn.1 ^ 2 + mn.2 ^ 2) / 2) : ℤ) : ℂ) * rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)
  else 0

theorem coef_split (x : ℝ) (hSD : ∀ r1 r2 : ℕ, r1 < 52 → r2 < 52 → SD r1 r2 = R r1 r2) (mn : ℤ × ℤ) :
    -I * mn.2 * SD (mn.1 % 52).toNat (mn.2 % 52).toNat * rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x) =
      Codd x mn + Ceven x mn := by
  rw [hSD _ _ (by omega) (by omega), R_eq]
  unfold Codd Ceven
  split_ifs <;> ring

theorem Gk_eq_odd_tsum {x : ℝ} (hx : 0 < x) (hSD : ∀ r1 r2 : ℕ, r1 < 52 → r2 < 52 → SD r1 r2 = R r1 r2)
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
    Codd x (a - b, a + b) = ((-26 * ((a + b) * chi4i (a + b)) * chi13i (a ^ 2 + b ^ 2) : ℤ) : ℂ) *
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



theorem chi13i_abs (n : ℤ) : |(chi13i n : ℝ)| ≤ 1 := by
  unfold chi13i; split_ifs <;> norm_num

theorem Ceven_summable {x : ℝ} (hx : 0 < x) : Summable (Ceven x) := by
  refine Summable.of_norm_bounded ((gauss_abs_summable hx).mul_left 26) (fun v => ?_)
  unfold Ceven
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hc := chi13i_abs ((v.1 ^ 2 + v.2 ^ 2) / 2)
    have hk : |((26 * v.2 * chi13i ((v.1 ^ 2 + v.2 ^ 2) / 2) * (-1) ^ ((v.2 % 52).toNat / 2) : ℤ) : ℝ)| ≤
        26 * ((|v.1| + |v.2| : ℤ) : ℝ) := by
      push_cast
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      have h1 := abs_nonneg (v.1 : ℝ)
      have h2 := abs_nonneg (v.2 : ℝ)
      have h3 : |(26 : ℝ)| = 26 := by norm_num
      rw [h3]
      nlinarith [abs_nonneg ((chi13i ((v.1 ^ 2 + v.2 ^ 2) / 2) : ℤ) : ℝ)]
    have he := Real.exp_pos (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * x)
    calc _ ≤ 26 * ((|v.1| + |v.2| : ℤ) : ℝ) * rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * x) :=
          mul_le_mul_of_nonneg_right hk he.le
      _ = _ := by ring
  · simp only [norm_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.exp_pos _).le)

theorem Gk_qseries {x : ℝ} (hx : 0 < x) (hSD : ∀ r1 r2 : ℕ, r1 < 52 → r2 < 52 → SD r1 r2 = R r1 r2) :
    Gk x = -104 * ∑' n : ℕ, ((chi13i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) := by
  set w : ℕ → ℂ := fun n => ((chi13i n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) with hw'
  set g : ℤ × ℤ → ℂ := fun v => w (latN v) with hg'
  have hgv : ∀ v : ℤ × ℤ, g v = ((chi13i (v.1 ^ 2 + v.2 ^ 2) : ℤ) : ℂ) * rexp (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x) := by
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
    have hc := chi13i_abs (v.1 ^ 2 + v.2 ^ 2)
    have he := Real.exp_pos (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x)
    have hle : |((chi13i (v.1 ^ 2 + v.2 ^ 2) : ℤ) : ℝ)| * rexp (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x) ≤
        rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * (2 * x)) := by
      rw [show -π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * (2 * x) = -π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x by ring]
      nlinarith
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [Gk_eq_odd_tsum hx hSD (Ceven_summable hx), Codd_reindex]
  have hpt : ∀ ab : ℤ × ℤ, Codd x (ab.1 - ab.2, ab.1 + ab.2) = (-26 : ℂ) * ((hw ab : ℂ) * g ab) := by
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

/-! E13K new piece 2: THE DUAL RESIDUE FORMULA, symbolically (replaces E5's 400 brute-force residue
certificates). SD(r1, r2) = (i^r2 + i^(2 r1 + 3 r2)) · 13 · χ13(r1² + r2²): CRT splits the 338 classes into
{(1,0),(3,2)} mod 4 times (ZMod 13)², and the ZMod 13 double sum Σ χ(a²+b²) ψ(10(b s + a t)) is the split
hyperbolic form (a+5b)(a−5b) (5² = −1), two twisted Gauss sums, and g² = χ(−1)·13 = 13. -/

theorem ζ52_pow_52 : ζ52 ^ 52 = 1 := by
  rw [ζ52_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 52 / 52 = 2 * Real.pi * I by ring]
  exact Complex.exp_two_pi_mul_I

theorem ζ52_pow_mod (k : ℕ) : ζ52 ^ (k % 52) = ζ52 ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 52, pow_add, pow_mul, ζ52_pow_52, one_pow, mul_one]

theorem ζ52_pow_congr {a b : ℕ} (h : a ≡ b [MOD 52]) : ζ52 ^ a = ζ52 ^ b := by
  rw [← ζ52_pow_mod a, show a % 52 = b % 52 from h, ζ52_pow_mod]

theorem psi13_nat (k : ℕ) : (ZMod.stdAddChar ((k : ℕ) : ZMod 13) : ℂ) = ζ52 ^ (4 * k) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ζ52_pow]
  congr 1; push_cast; ring

theorem chi13_quad (n : ℤ) : E13L.chi13Z n = quadraticChar (ZMod 13) (n : ZMod 13) := by
  have h1 : ((n : ℤ) : ZMod 13) = (((n % 13 : ℤ)) : ZMod 13) := (ZMod.intCast_mod n 13).symm
  have h2 : E13L.chi13Z n = E13L.chi13Z (n % 13) := by
    unfold E13L.chi13Z; rw [Int.emod_emod_of_dvd n (dvd_refl (13 : ℤ))]
  rw [h1, h2]
  have h0 : 0 ≤ n % 13 := Int.emod_nonneg n (by norm_num)
  have h13 : n % 13 < 13 := Int.emod_lt_of_pos n (by norm_num)
  generalize n % 13 = k at h0 h13 ⊢
  interval_cases k <;> decide

/-- the twisted quadratic Gauss sum, any odd prime (weakbsd/solve/gauss_gen.lean, CLEAN). -/
theorem quad_twisted_sum (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (ψ : AddChar (ZMod p) ℂ) (b : ZMod p) :
    ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℂ) * ψ (a * b) =
      (quadraticChar (ZMod p) b : ℂ) * gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ψ := by
  set χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχ
  by_cases hb : b = 0
  · subst hb
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, quadraticChar_zero, Int.cast_zero, zero_mul]
    have hne : quadraticChar (ZMod p) ≠ 1 := quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp)
    have h := MulChar.sum_eq_zero_of_ne_one (χ := quadraticChar (ZMod p)) hne
    exact_mod_cast h
  · have hu : IsUnit b := Ne.isUnit hb
    have hg := gaussSum_mulShift χ ψ hu.unit
    have hlhs : gaussSum χ (AddChar.mulShift ψ b) = ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℂ) * ψ (a * b) := by
      unfold gaussSum
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [hχ, AddChar.mulShift_apply, mul_comm]
    rw [← hlhs]
    have hg' : (quadraticChar (ZMod p) b : ℂ) * gaussSum χ (AddChar.mulShift ψ b) = gaussSum χ ψ := by
      simpa [hχ] using hg
    have hsq : (quadraticChar (ZMod p) b : ℂ) * (quadraticChar (ZMod p) b : ℂ) = 1 := by
      have := quadraticChar_sq_one hb
      rw [sq] at this; exact_mod_cast this
    calc gaussSum χ (AddChar.mulShift ψ b)
        = ((quadraticChar (ZMod p) b : ℂ) * (quadraticChar (ZMod p) b : ℂ)) * gaussSum χ (AddChar.mulShift ψ b) := by
          rw [hsq, one_mul]
      _ = (quadraticChar (ZMod p) b : ℂ) * gaussSum χ ψ := by rw [mul_assoc, hg']

theorem gauss13_sq :
    gaussSum ((quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ)) (ZMod.stdAddChar (N := 13)) ^ 2 = 13 := by
  have hne : (quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ) ≠ 1 := by
    intro h
    have h2 := DFunLike.congr_fun h (2 : ZMod 13)
    rw [MulChar.ringHomComp_apply, MulChar.one_apply (Ne.isUnit (by decide : (2 : ZMod 13) ≠ 0))] at h2
    have : quadraticChar (ZMod 13) 2 = -1 := by decide
    rw [this] at h2; norm_num at h2
  have hq : ((quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ)).IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod 13)).comp _
  rw [gaussSum_sq hne hq (ZMod.isPrimitive_stdAddChar 13), MulChar.ringHomComp_apply]
  have : quadraticChar (ZMod 13) (-1) = 1 := by decide
  rw [this, ZMod.card]; norm_num

noncomputable def Tm (s t a b : ZMod 13) : ℂ :=
  ((quadraticChar (ZMod 13) (a ^ 2 + b ^ 2) : ℤ) : ℂ) * ZMod.stdAddChar (10 * (b * s + a * t))

theorem B13 (s t : ZMod 13) :
    ∑ a : ZMod 13, ∑ b : ZMod 13, Tm s t a b = 13 * ((quadraticChar (ZMod 13) (s ^ 2 + t ^ 2) : ℤ) : ℂ) := by
  have h13 : (13 : ZMod 13) = 0 := by decide
  set ψ : AddChar (ZMod 13) ℂ := ZMod.stdAddChar with hψ
  obtain ⟨σ, hσ⟩ : ∃ σ : ZMod 13, σ = 10 * (4 * s + 7 * t) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ZMod 13, τ = 10 * (7 * t - 4 * s) := ⟨_, rfl⟩
  let e : ZMod 13 × ZMod 13 ≃ ZMod 13 × ZMod 13 :=
    { toFun := fun p => (p.1 + 5 * p.2, p.1 - 5 * p.2)
      invFun := fun q => (7 * (q.1 + q.2), 4 * (q.1 - q.2))
      left_inv := fun p => by
        refine Prod.ext ?_ ?_
        · show 7 * ((p.1 + 5 * p.2) + (p.1 - 5 * p.2)) = p.1; linear_combination (p.1) * h13
        · show 4 * ((p.1 + 5 * p.2) - (p.1 - 5 * p.2)) = p.2; linear_combination (3 * p.2) * h13
      right_inv := fun q => by
        refine Prod.ext ?_ ?_
        · show 7 * (q.1 + q.2) + 5 * (4 * (q.1 - q.2)) = q.1; linear_combination (2 * q.1 - q.2) * h13
        · show 7 * (q.1 + q.2) - 5 * (4 * (q.1 - q.2)) = q.2; linear_combination (-q.1 + 2 * q.2) * h13 }
  rw [← Fintype.sum_prod_type' (fun a b => Tm s t a b)]
  rw [Fintype.sum_equiv e _ (fun q => (((quadraticChar (ZMod 13) q.1 : ℤ) : ℂ) * ψ (q.1 * σ)) *
      (((quadraticChar (ZMod 13) q.2 : ℤ) : ℂ) * ψ (q.2 * τ))) ?_]
  · rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, quad_twisted_sum 13 (by norm_num) ψ σ, quad_twisted_sum 13 (by norm_num) ψ τ]
    have hg := gauss13_sq
    have hst : σ * τ = -1 * (s ^ 2 + t ^ 2) := by
      rw [hσ, hτ]; linear_combination (377 * t ^ 2 - 123 * s ^ 2) * h13
    have hm1 : quadraticChar (ZMod 13) (-1) = 1 := by decide
    calc ((quadraticChar (ZMod 13) σ : ℂ) * gaussSum ((quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ)) ψ) *
          ((quadraticChar (ZMod 13) τ : ℂ) * gaussSum ((quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ)) ψ)
        = ((quadraticChar (ZMod 13) (σ * τ) : ℤ) : ℂ) *
            gaussSum ((quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ)) ψ ^ 2 := by
          rw [map_mul]; push_cast; ring
      _ = 13 * ((quadraticChar (ZMod 13) (s ^ 2 + t ^ 2) : ℤ) : ℂ) := by
          rw [hst, map_mul, hm1, one_mul, hψ, hg]; ring
  · intro p
    obtain ⟨a, b⟩ := p
    show Tm s t a b = (((quadraticChar (ZMod 13) (a + 5 * b) : ℤ) : ℂ) * ψ ((a + 5 * b) * σ)) *
      (((quadraticChar (ZMod 13) (a - 5 * b) : ℤ) : ℂ) * ψ ((a - 5 * b) * τ))
    have hq : a ^ 2 + b ^ 2 = (a + 5 * b) * (a - 5 * b) := by linear_combination (2 * b ^ 2) * h13
    have hx : 10 * (b * s + a * t) = (a + 5 * b) * σ + (a - 5 * b) * τ := by
      rw [hσ, hτ]; linear_combination (-(10 * a * t + 30 * b * s)) * h13
    unfold Tm
    rw [hq, map_mul, hx, AddChar.map_add_eq_mul]
    push_cast; ring

theorem sum_range13 (f : ZMod 13 → ℂ) : ∑ a ∈ Finset.range 13, f (a : ZMod 13) = ∑ a : ZMod 13, f a := by
  rw [← Fin.sum_univ_eq_sum_range (fun a => f (a : ZMod 13)) 13]
  exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun i => congrArg f (ZMod.natCast_zmod_val (n := 13) i))

theorem B13r (s t : ZMod 13) :
    ∑ a ∈ Finset.range 13, ∑ b ∈ Finset.range 13, Tm s t (a : ZMod 13) (b : ZMod 13) =
      13 * ((quadraticChar (ZMod 13) (s ^ 2 + t ^ 2) : ℤ) : ℂ) := by
  calc ∑ a ∈ Finset.range 13, ∑ b ∈ Finset.range 13, Tm s t (a : ZMod 13) (b : ZMod 13)
      = ∑ a ∈ Finset.range 13, ∑ b : ZMod 13, Tm s t (a : ZMod 13) b :=
        Finset.sum_congr rfl (fun a _ => sum_range13 (fun b => Tm s t (a : ZMod 13) b))
    _ = ∑ a : ZMod 13, ∑ b : ZMod 13, Tm s t a b := sum_range13 (fun a => ∑ b : ZMod 13, Tm s t a b)
    _ = _ := B13 s t

theorem crt52 (x : ℤ) (h0 : 0 ≤ x) (h1 : x < 52) : (13 * (x % 4) + 40 * (x % 13)) % 52 = x := by
  interval_cases x <;> decide

/-- the CRT reindex of the 338 residue classes: (c, a, b) ↦ (13(1+2c) + 40a mod 52, 26c + 40b mod 52). -/
theorem SD_reindex (r1 r2 : ℕ) :
    SD r1 r2 = ∑ y ∈ Finset.range 2 ×ˢ (Finset.range 13 ×ˢ Finset.range 13),
      I ^ (2 * y.1 * r1 + (1 + 2 * y.1) * r2) * Tm (r1 : ZMod 13) (r2 : ZMod 13) (y.2.1 : ZMod 13) (y.2.2 : ZMod 13) := by
  unfold SD
  symm
  refine Finset.sum_nbij' (fun y => ((((13 * (1 + 2 * y.1) + 40 * y.2.1 : ℕ) : ℤ) % 52),
      (((13 * (2 * y.1) + 40 * y.2.2 : ℕ) : ℤ) % 52)))
    (fun i => (((i.1 % 4) / 2).toNat, ((i.1 % 13).toNat, (i.2 % 13).toNat))) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_range] at hy
    rw [E13L.mem_S13]; unfold Normd; simp only; omega
  · intro i hi
    rw [E13L.mem_S13] at hi; unfold Normd at hi
    simp only [Finset.mem_product, Finset.mem_range]; omega
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_range] at hy
    obtain ⟨c, a, b⟩ := y
    simp only at hy ⊢
    obtain ⟨hc, ha, hb⟩ := hy
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only
    · interval_cases c <;> interval_cases a <;> decide
    · interval_cases c <;> interval_cases a <;> decide
    · interval_cases c <;> interval_cases b <;> decide
  · intro i hi
    rw [E13L.mem_S13] at hi; unfold Normd at hi
    obtain ⟨r, q⟩ := i
    simp only at hi ⊢
    refine Prod.ext ?_ ?_ <;> simp only
    · have e : (((13 * (1 + 2 * (r % 4 / 2).toNat) + 40 * (r % 13).toNat : ℕ) : ℤ)) =
          13 * (r % 4) + 40 * (r % 13) := by push_cast; omega
      rw [e]; exact crt52 r (by omega) (by omega)
    · have e : (((13 * (2 * (r % 4 / 2).toNat) + 40 * (q % 13).toNat : ℕ) : ℤ)) =
          13 * (q % 4) + 40 * (q % 13) := by push_cast; omega
      rw [e]; exact crt52 q (by omega) (by omega)
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_range] at hy
    obtain ⟨c, a, b⟩ := y
    simp only at hy ⊢
    set r : ℤ := ((13 * (1 + 2 * c) + 40 * a : ℕ) : ℤ) % 52 with hr
    set q : ℤ := ((13 * (2 * c) + 40 * b : ℕ) : ℤ) % 52 with hq
    have hN : Normd r q := by unfold Normd; omega
    have hr13 : ((r : ℤ) : ZMod 13) = (a : ZMod 13) := by
      rw [← ZMod.intCast_mod r 13, show r % ((13 : ℕ) : ℤ) = ((a : ℕ) : ℤ) by omega]; push_cast; rfl
    have hq13 : ((q : ℤ) : ZMod 13) = (b : ZMod 13) := by
      rw [← ZMod.intCast_mod q 13, show q % ((13 : ℕ) : ℤ) = ((b : ℕ) : ℤ) by omega]; push_cast; rfl
    have hW : (E13L.W13 r q : ℂ) = ((quadraticChar (ZMod 13) ((a : ZMod 13) ^ 2 + (b : ZMod 13) ^ 2) : ℤ) : ℂ) := by
      unfold E13L.W13
      rw [if_pos hN, chi13_quad]
      push_cast
      rw [hr13, hq13]
    have hqm : q.toNat ≡ 13 * (2 * c) + 40 * b [MOD 52] := by unfold Nat.ModEq; omega
    have hrm : r.toNat ≡ 13 * (1 + 2 * c) + 40 * a [MOD 52] := by unfold Nat.ModEq; omega
    have hz : ζ52 ^ ((q.toNat * r1 + r.toNat * r2) % 52) =
        I ^ (2 * c * r1 + (1 + 2 * c) * r2) * ZMod.stdAddChar (10 * ((b : ZMod 13) * (r1 : ZMod 13) + (a : ZMod 13) * (r2 : ZMod 13))) := by
      rw [ζ52_pow_mod, ζ52_pow_congr ((hqm.mul_right r1).add (hrm.mul_right r2))]
      rw [show (13 * (2 * c) + 40 * b) * r1 + (13 * (1 + 2 * c) + 40 * a) * r2 =
          13 * (2 * c * r1 + (1 + 2 * c) * r2) + 4 * (10 * (b * r1 + a * r2)) by ring]
      rw [pow_add, pow_mul, ζ52_thirteen', ← psi13_nat]
      push_cast; ring_nf
    rw [hW, hz]
    unfold Tm
    ring

theorem SD_formula (r1 r2 : ℕ) :
    SD r1 r2 = (I ^ r2 + I ^ (2 * r1 + 3 * r2)) * (13 * ((E13L.chi13Z ((r1 ^ 2 + r2 ^ 2 : ℕ) : ℤ) : ℤ) : ℂ)) := by
  rw [SD_reindex, Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Finset.sum_product, ← Finset.mul_sum]
  rw [B13r, chi13_quad]
  push_cast
  ring_nf

/-! E13K new piece 3: SD = R on every residue pair (r1, r2) mod 52. -/

theorem chi13_two_mul (k : ℤ) : E13L.chi13Z (2 * k) = -chi13i k := by
  unfold E13L.chi13Z chi13i
  have h : (2 * k) % 13 = (2 * (k % 13)) % 13 := by omega
  rw [h]
  have h0 : 0 ≤ k % 13 := Int.emod_nonneg k (by norm_num)
  have h1 : k % 13 < 13 := Int.emod_lt_of_pos k (by norm_num)
  generalize k % 13 = j at h0 h1 ⊢
  interval_cases j <;> decide

theorem S_all (r1 r2 : ℕ) (h1 : r1 < 52) (h2 : r2 < 52) : SD r1 r2 = R r1 r2 := by
  rw [SD_formula]
  unfold R
  rw [ζ52_thirteen']
  have hI : I ^ (2 * r1 + 3 * r2) = I ^ r2 * (-1) ^ (r1 + r2) := by
    rw [show 2 * r1 + 3 * r2 = r2 + 2 * (r1 + r2) by ring, pow_add, pow_mul, Complex.I_sq]
  have hI4 : I ^ r2 = I ^ (r2 % 4) := by
    conv_lhs => rw [← Nat.mod_add_div r2 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
  rw [hI, hI4]
  have e1 : r1 ^ 2 % 2 = r1 % 2 := by
    rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one r1 with h | h <;> rw [h]
  have e2 : r2 ^ 2 % 2 = r2 % 2 := by
    rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one r2 with h | h <;> rw [h]
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  rcases (by omega : r1 % 2 = 0 ∨ r1 % 2 = 1) with a1 | a1 <;>
  rcases (by omega : r2 % 4 = 0 ∨ r2 % 4 = 1 ∨ r2 % 4 = 2 ∨ r2 % 4 = 3) with b | b | b | b
  -- r1 even
  · have hn : r1 ^ 2 + r2 ^ 2 = 2 * ((r1 ^ 2 + r2 ^ 2) / 2) := by omega
    have hsq : (((r1 ^ 2 + r2 ^ 2 : ℕ) : ℤ)) = 2 * (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) := by exact_mod_cast hn
    rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, b, Even.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩, hsq,
      chi13_two_mul, Even.neg_one_pow ⟨r2 / 4, by omega⟩]
    push_cast; ring
  · rw [if_neg (by omega), if_neg (by omega), b, Odd.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩]; ring
  · have hn : r1 ^ 2 + r2 ^ 2 = 2 * ((r1 ^ 2 + r2 ^ 2) / 2) := by omega
    have hsq : (((r1 ^ 2 + r2 ^ 2 : ℕ) : ℤ)) = 2 * (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) := by exact_mod_cast hn
    rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, b, Even.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩, hsq,
      chi13_two_mul, Odd.neg_one_pow ⟨r2 / 4, by omega⟩, Complex.I_sq]
    push_cast; ring
  · rw [if_neg (by omega), if_neg (by omega), b, Odd.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩]; ring
  -- r1 odd
  · rw [if_neg (by omega), if_neg (by omega), b, Odd.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩]; ring
  · have hn : r1 ^ 2 + r2 ^ 2 = 2 * ((r1 ^ 2 + r2 ^ 2) / 2) := by omega
    have hsq : (((r1 ^ 2 + r2 ^ 2 : ℕ) : ℤ)) = 2 * (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) := by exact_mod_cast hn
    have hc4 : chi4i (r2 : ℤ) = 1 := by unfold chi4i; rw [if_pos (by omega)]
    rw [if_pos ⟨by omega, by omega⟩, b, Even.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩, hsq, chi13_two_mul, hc4]
    push_cast; ring
  · rw [if_neg (by omega), if_neg (by omega), b, Odd.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩]; ring
  · have hn : r1 ^ 2 + r2 ^ 2 = 2 * ((r1 ^ 2 + r2 ^ 2) / 2) := by omega
    have hsq : (((r1 ^ 2 + r2 ^ 2 : ℕ) : ℤ)) = 2 * (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) := by exact_mod_cast hn
    have hc4 : chi4i (r2 : ℤ) = -1 := by unfold chi4i; rw [if_neg (by omega), if_pos (by omega)]
    rw [if_pos ⟨by omega, by omega⟩, b, Even.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩, hsq, chi13_two_mul, hc4, hI3]
    push_cast; ring

/-! E13K new piece 4: Fr13(1/x) = x²·Gk(x) blockwise, and THE E13 KERNEL FUNCTIONAL EQUATION. -/

theorem Fr13_inv {x : ℝ} (hx : 0 < x) : ((Fr13 (1 / x) : ℝ) : ℂ) = ((x ^ (2 : ℝ) : ℝ) : ℂ) * Gk x := by
  unfold Fr13 Gk
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := (cmFEPair ((((i.2 : ℝ) / 52 : ℝ)) : UnitAddCircle) ((((i.1 : ℝ) / 52 : ℝ)) : UnitAddCircle)).h_feq x hx
  simp only [cmFEPair, one_mul, smul_eq_mul] at h
  rw [Complex.ofReal_mul, h]
  push_cast; ring

theorem Gk_qseries_final {x : ℝ} (hx : 0 < x) :
    Gk x = -104 * ∑' n : ℕ, ((chi13i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) :=
  Gk_qseries hx (fun r1 r2 h1 h2 => S_all r1 r2 h1 h2)

end E13K

open HurwitzZeta in
theorem Fr13_FE (x : ℝ) (hx : 0 < x) : Fr13 (1 / x) = -(5408 * x ^ 2) * Fr13 (5408 * x) := by
  have hinv := E13K.Fr13_inv hx
  have hG := E13K.Gk_qseries_final hx
  have hF := E13L.F13_qseries (2 * x) (by positivity)
  have h5408 : Fr13 (5408 * x) =
      (1 / 52) * ∑' n : ℕ, (E13L.c13 n : ℝ) * Real.exp (-(Real.pi * n * (2 * x))) := by
    rw [← hF]; unfold Fr13
    rw [show (2704 : ℝ) * (2 * x) = 5408 * x by ring]
  have hsum : ∑' n : ℕ, ((E13K.chi13i n * hc n : ℤ) : ℂ) * ((Real.exp (-(2 * Real.pi * n * x)) : ℝ) : ℂ) =
      ((∑' n : ℕ, (E13L.c13 n : ℝ) * Real.exp (-(Real.pi * n * (2 * x))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr (fun n => ?_)
    have hc : E13L.c13 n = E13K.chi13i n * hc n := rfl
    rw [hc]; push_cast; ring_nf
  have hx2 : ((x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by rw [Real.rpow_two]; push_cast; ring
  apply Complex.ofReal_injective
  rw [hinv, hG, hsum, h5408, hx2]
  push_cast; ring

#print axioms Fr13_FE

