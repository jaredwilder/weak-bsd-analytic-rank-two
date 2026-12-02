import Mathlib

open Finset

namespace JTP

/-- tri j = j(j-1)/2, defined without division. -/
def tri : ℕ → ℕ
  | 0 => 0
  | j + 1 => tri j + j

variable {R : Type*} [CommRing R]

/-- Gaussian binomial by the Pascal rule [n+1,k+1] = [n,k] + q^(k+1) [n,k+1]. -/
def qb (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qb q n k + q ^ (k + 1) * qb q n (k + 1)

lemma qb_zero_right (q : R) (n : ℕ) : qb q n 0 = 1 := by cases n <;> rfl

lemma qb_succ (q : R) (n k : ℕ) : qb q (n + 1) (k + 1) = qb q n k + q ^ (k + 1) * qb q n (k + 1) := rfl

lemma qb_gt (q : R) : ∀ n k, n < k → qb q n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [qb_succ, qb_gt q n k (by omega), qb_gt q n (k + 1) (by omega)]; ring

/-- **q-binomial theorem** (finite, no division). -/
theorem qbinom (q : R) : ∀ (N : ℕ) (z : R),
    ∏ i ∈ range N, (1 + z * q ^ i) = ∑ j ∈ range (N + 1), q ^ tri j * qb q N j * z ^ j
  | 0, z => by simp [tri, qb_zero_right]
  | N + 1, z => by
    have ih := qbinom q N (z * q)
    rw [prod_range_succ', pow_zero, mul_one]
    have e : ∏ i ∈ range N, (1 + z * q ^ (i + 1)) = ∏ i ∈ range N, (1 + z * q * q ^ i) := by
      refine prod_congr rfl fun i _ => ?_; ring
    rw [e, ih]
    set S := ∑ j ∈ range (N + 1), q ^ tri j * qb q N j * (z * q) ^ j
    have hS : S = 1 + ∑ j ∈ range (N + 1), q ^ tri (j + 1) * qb q N (j + 1) * (z * q) ^ (j + 1) := by
      rw [show S = ∑ j ∈ range (N + 2), q ^ tri j * qb q N j * (z * q) ^ j by
        rw [sum_range_succ _ (N + 1), qb_gt q N (N + 1) (by omega)]; simp [S]]
      rw [sum_range_succ', add_comm]; simp [tri, qb_zero_right]
    rw [sum_range_succ']
    have h2 : ∑ j ∈ range (N + 1), q ^ tri (j + 1) * qb q (N + 1) (j + 1) * z ^ (j + 1) =
        z * S + (S - 1) := by
      have hS' : S - 1 = ∑ j ∈ range (N + 1),
          q ^ tri (j + 1) * qb q N (j + 1) * (z * q) ^ (j + 1) := by rw [hS]; ring
      rw [hS']; simp only [S, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [qb_succ]; simp only [tri]; ring
    rw [h2]; simp [tri, qb_zero_right]; ring

/-- (q;q)_m -/
def pp (q : R) (m : ℕ) : R := ∏ i ∈ range m, (1 - q ^ (i + 1))

lemma qb_self (q : R) : ∀ N, qb q N N = 1
  | 0 => rfl
  | N + 1 => by rw [qb_succ, qb_self q N, qb_gt q N (N + 1) (by omega)]; ring

lemma qb_closed (q : R) : ∀ N j, j ≤ N → qb q N j * pp q j * pp q (N - j) = pp q N
  | N, 0, _ => by simp [qb_zero_right, pp]
  | 0, j + 1, h => by omega
  | N + 1, j + 1, h => by
    rw [qb_succ]
    have ih1 := qb_closed q N j (by omega)
    have e1 : pp q (j + 1) = pp q j * (1 - q ^ (j + 1)) := by simp [pp, prod_range_succ]
    have e3 : pp q (N + 1) = pp q N * (1 - q ^ (N + 1)) := by simp [pp, prod_range_succ]
    rw [show N + 1 - (j + 1) = N - j by omega, e1, e3]
    rcases Nat.lt_or_ge j N with hj | hj
    · have ih2 := qb_closed q N (j + 1) (by omega)
      have e2 : pp q (N - j) = pp q (N - (j + 1)) * (1 - q ^ (N - j)) := by
        rw [show N - j = N - (j + 1) + 1 by omega]; simp [pp, prod_range_succ]
      have e4 : q ^ (j + 1) * q ^ (N - j) = q ^ (N + 1) := by rw [← pow_add]; congr 1; omega
      calc (qb q N j + q ^ (j + 1) * qb q N (j + 1)) * (pp q j * (1 - q ^ (j + 1))) * pp q (N - j)
          = (qb q N j * pp q j * pp q (N - j)) * (1 - q ^ (j + 1)) +
            q ^ (j + 1) * (1 - q ^ (N - j)) * (qb q N (j + 1) * (pp q j * (1 - q ^ (j + 1))) *
              pp q (N - (j + 1))) := by rw [e2]; ring
        _ = pp q N * (1 - q ^ (N + 1)) := by
              rw [← e1, ih1, ih2, ← e4]; ring
    · have hjN : j = N := le_antisymm (by omega) hj
      subst hjN
      rw [qb_self, qb_gt q j (j + 1) (by omega), Nat.sub_self]
      simp [pp]

lemma tri2 : ∀ m, 2 * tri m + m = m * m
  | 0 => rfl
  | m + 1 => by simp only [tri]; have := tri2 m; nlinarith

lemma ptri (q : R) : ∀ n, ∏ i ∈ range n, q ^ (i + 1) = q ^ tri (n + 1)
  | 0 => by simp [tri]
  | n + 1 => by rw [prod_range_succ, ptri q n, ← pow_add]; simp [tri]

lemma ex1 (n k : ℕ) (h : k ≤ n) : tri (n - k) + tri (n + 1) = n * (n - k) + tri (k + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show k + d - k = d by omega]
  have a := tri2 d; have b := tri2 (k + d + 1); have c := tri2 (k + 1)
  have : tri (k + d + 1) = tri (k + d) + (k + d) := rfl
  nlinarith

lemma ex2 (n k : ℕ) : tri (n + 1 + k) + tri (n + 1) = n * (n + 1 + k) + tri (k + 1) := by
  have a := tri2 (n + 1 + k); have b := tri2 (n + 1); have c := tri2 (k + 1)
  nlinarith

lemma qb_symm {K : Type*} [Field K] (q : K) (hpp : ∀ m, pp q m ≠ 0) (N j : ℕ) (h : j ≤ N) :
    qb q N (N - j) = qb q N j := by
  have h1 := qb_closed q N j h
  have h2 := qb_closed q N (N - j) (by omega)
  rw [show N - (N - j) = j by omega] at h2
  have hj := hpp j; have hNj := hpp (N - j)
  have : qb q N (N - j) * (pp q j * pp q (N - j)) = qb q N j * (pp q j * pp q (N - j)) := by
    rw [← mul_assoc, ← mul_assoc]; rw [mul_right_comm, h2, h1]
  exact mul_right_cancel₀ (mul_ne_zero hj hNj) this

/-- **Finite master identity** (finite Jacobi triple product, paired). -/
theorem fm (q : ℂ) (hq : q ≠ 0) (hpp : ∀ m, pp q m ≠ 0) (n : ℕ) (b : ℂ) :
    (1 - b) * ∏ i ∈ range n, ((q ^ (i + 1) - b) * (1 - b * q ^ (i + 1))) =
      ∑ k ∈ range (n + 1), (-1) ^ (n - k) * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k) *
        (b ^ (n - k) - b ^ (n + k + 1)) := by
  have H := qbinom q (2 * n + 1) (-b * (q ^ n)⁻¹)
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq
  have hT : q ^ tri (n + 1) ≠ 0 := pow_ne_zero _ hq
  -- left side
  have P1 : ∏ i ∈ range n, (1 + -b * (q ^ n)⁻¹ * q ^ i) =
      ∏ i ∈ range n, ((q ^ (i + 1) - b) / q ^ (i + 1)) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have e : q ^ n = q ^ (n - 1 - i) * q ^ (i + 1) := by rw [← pow_add]; congr 1; omega
    have h1 : q ^ (i + 1) ≠ 0 := pow_ne_zero _ hq
    have h2 : q ^ (n - 1 - i) ≠ 0 := pow_ne_zero _ hq
    rw [e]; field_simp; ring
  have P2 : ∏ i ∈ range n, (1 + -b * (q ^ n)⁻¹ * q ^ (n + (i + 1))) =
      ∏ i ∈ range n, (1 - b * q ^ (i + 1)) := by
    refine prod_congr rfl fun i _ => ?_
    rw [pow_add]; field_simp; ring
  have L : (∏ i ∈ range (2 * n + 1), (1 + -b * (q ^ n)⁻¹ * q ^ i)) * q ^ tri (n + 1) =
      (1 - b) * ∏ i ∈ range n, ((q ^ (i + 1) - b) * (1 - b * q ^ (i + 1))) := by
    rw [show 2 * n + 1 = n + (n + 1) by ring, prod_range_add, prod_range_succ', P1, P2,
      prod_mul_distrib, prod_div_distrib, ptri]
    field_simp; ring
  rw [← L, H, sum_mul]
  -- right side
  set c : ℕ → ℂ := fun j => q ^ tri j * qb q (2 * n + 1) j * (-b * (q ^ n)⁻¹) ^ j * q ^ tri (n + 1)
    with hc
  have C1 : ∀ k ≤ n, c (n - k) = (-1) ^ (n - k) * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k) *
      b ^ (n - k) := by
    intro k hk
    have e : q ^ tri (n - k) * q ^ tri (n + 1) = (q ^ n) ^ (n - k) * q ^ tri (k + 1) := by
      rw [← pow_add, ← pow_mul, ← pow_add, ex1 n k hk]
    simp only [hc]
    rw [mul_pow, neg_pow, inv_pow]
    calc q ^ tri (n - k) * qb q (2 * n + 1) (n - k) * ((-1) ^ (n - k) * b ^ (n - k) *
          ((q ^ n) ^ (n - k))⁻¹) * q ^ tri (n + 1)
        = (q ^ tri (n - k) * q ^ tri (n + 1)) * qb q (2 * n + 1) (n - k) * ((-1) ^ (n - k) *
          b ^ (n - k)) * ((q ^ n) ^ (n - k))⁻¹ := by ring
      _ = _ := by rw [e]; field_simp
  have C2 : ∀ k ≤ n, c (n + 1 + k) = -((-1) ^ (n - k) * q ^ tri (k + 1) *
      qb q (2 * n + 1) (n - k) * b ^ (n + k + 1)) := by
    intro k hk
    have e : q ^ tri (n + 1 + k) * q ^ tri (n + 1) = (q ^ n) ^ (n + 1 + k) * q ^ tri (k + 1) := by
      rw [← pow_add, ← pow_mul, ← pow_add, ex2 n k]
    have s : qb q (2 * n + 1) (n + 1 + k) = qb q (2 * n + 1) (n - k) := by
      rw [← qb_symm q hpp (2 * n + 1) (n - k) (by omega)]; congr 1; omega
    have sg : (-1 : ℂ) ^ (n + 1 + k) = -(-1) ^ (n - k) := by
      rw [show n + 1 + k = (n - k) + 2 * k + 1 by omega, pow_succ, pow_add, pow_mul]; simp
    simp only [hc]
    rw [mul_pow, neg_pow, inv_pow, s, sg, show n + k + 1 = n + 1 + k by ring]
    calc q ^ tri (n + 1 + k) * qb q (2 * n + 1) (n - k) * (-(-1) ^ (n - k) * b ^ (n + 1 + k) *
          ((q ^ n) ^ (n + 1 + k))⁻¹) * q ^ tri (n + 1)
        = -((q ^ tri (n + 1 + k) * q ^ tri (n + 1)) * qb q (2 * n + 1) (n - k) * ((-1) ^ (n - k) *
          b ^ (n + 1 + k)) * ((q ^ n) ^ (n + 1 + k))⁻¹) := by ring
      _ = _ := by rw [e]; field_simp
  have split : ∑ j ∈ range (2 * n + 1 + 1), c j =
      ∑ k ∈ range (n + 1), c (n - k) + ∑ k ∈ range (n + 1), c (n + 1 + k) := by
    rw [show 2 * n + 1 + 1 = (n + 1) + (n + 1) by ring, sum_range_add]
    congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k _ => ?_
    congr 1
  rw [show (∑ j ∈ range (2 * n + 1 + 1), q ^ tri j * qb q (2 * n + 1) j * (-b * (q ^ n)⁻¹) ^ j *
      q ^ tri (n + 1)) = ∑ j ∈ range (2 * n + 1 + 1), c j from rfl, split, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  rw [C1 k hk', C2 k hk']; ring

lemma negpow_sub (n k : ℕ) (h : k ≤ n) : (-1 : ℂ) ^ (n - k) = (-1) ^ n * (-1) ^ k := by
  have : (-1 : ℂ) ^ n = (-1) ^ (n - k) * (-1) ^ k := by rw [← pow_add]; congr 1; omega
  rw [this, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

/-- **Finite Jacobi identity.** -/
theorem finJ (q : ℂ) (hq : q ≠ 0) (hpp : ∀ m, pp q m ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (2 * (k : ℂ) + 1) * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k) =
      pp q n ^ 2 := by
  let A : ℂ → ℂ := fun b => ∏ i ∈ range n, ((q ^ (i + 1) - b) * (1 - b * q ^ (i + 1)))
  let B : ℂ → ℂ := fun b => ∑ k ∈ range (n + 1), (-1) ^ (n - k) * q ^ tri (k + 1) *
    qb q (2 * n + 1) (n - k) * (b ^ (n - k) * ∑ i ∈ range (2 * k + 1), b ^ i)
  have hAB : A = B := by
    refine Continuous.ext_on (dense_compl_singleton (1 : ℂ)) (by fun_prop) (by fun_prop) ?_
    intro b hb
    have hb1 : (1 - b) ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
    apply mul_left_cancel₀ hb1
    simp only [A, B]
    rw [fm q hq hpp n b, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by have := mem_range.mp hk; omega
    have g := mul_neg_geom_sum b (2 * k + 1)
    rw [show n + k + 1 = (n - k) + (2 * k + 1) by omega, pow_add]
    linear_combination (-(-1) ^ (n - k) * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k) * b ^ (n - k)) * g
  have h1 := congrFun hAB 1
  simp only [A, B, one_pow, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
  have hA : ∏ i ∈ range n, ((q ^ (i + 1) - 1) * (1 - q ^ (i + 1))) = (-1) ^ n * pp q n ^ 2 := by
    simp only [pp, sq, ← prod_mul_distrib]
    rw [show (-1 : ℂ) ^ n = ∏ i ∈ range n, (-1 : ℂ) by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => by ring
  rw [hA] at h1
  have : pp q n ^ 2 = (-1) ^ n * ((-1) ^ n * pp q n ^ 2) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  rw [this, h1, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  rw [negpow_sub n k hk']; push_cast
  have : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  linear_combination (-(-1) ^ k * (2 * (k : ℂ) + 1) * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k)) * this

/-- **Finite Gauss identity.** -/
theorem finG (q : ℂ) (hq : q ≠ 0) (hpp : ∀ m, pp q m ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), q ^ tri (k + 1) * qb q (2 * n + 1) (n - k) =
      (∏ i ∈ range n, (1 + q ^ (i + 1))) ^ 2 := by
  have h := fm q hq hpp n (-1)
  have e : ∀ k ∈ range (n + 1), (-1 : ℂ) ^ (n - k) * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k) *
      ((-1) ^ (n - k) - (-1) ^ (n + k + 1)) = 2 * (q ^ tri (k + 1) * qb q (2 * n + 1) (n - k)) := by
    intro k hk
    have hk' : k ≤ n := by have := mem_range.mp hk; omega
    have s : (-1 : ℂ) ^ (n + k + 1) = -(-1) ^ (n - k) := by
      rw [show n + k + 1 = (n - k) + 2 * k + 1 by omega, pow_succ, pow_add, pow_mul]; simp
    rw [s]
    have : ((-1 : ℂ) ^ (n - k)) * (-1) ^ (n - k) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (2 * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k)) * this
  rw [sum_congr rfl e, ← mul_sum] at h
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2
  rw [← h, sq, ← prod_mul_distrib]
  congr 1
  · norm_num
  · refine prod_congr rfl fun i _ => by ring

open Filter Topology

lemma one_sub_pow_ne (q : ℂ) (hq : ‖q‖ < 1) (i : ℕ) : 1 - q ^ (i + 1) ≠ 0 := by
  intro h
  have : ‖q ^ (i + 1)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  rw [norm_pow] at this
  have : ‖q‖ ^ (i + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq (by omega)
  linarith

lemma pp_ne (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) : pp q m ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => one_sub_pow_ne q hq i

lemma P_ne (q : ℂ) (hq : ‖q‖ < 1) : ∏' i : ℕ, (1 - q ^ (i + 1)) ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun i : ℕ => -q ^ (i + 1))
    (fun i => by simpa [sub_eq_add_neg] using one_sub_pow_ne q hq i)
    (by simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq))
  simpa [sub_eq_add_neg] using this

lemma pp_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (pp q) atTop (𝓝 (∏' i : ℕ, (1 - q ^ (i + 1)))) :=
  (ModularForm.multipliable_one_sub_pow hq).tendsto_prod_tprod_nat

lemma bdd_of_tendsto {f : ℕ → ℂ} {a : ℂ} (h : Tendsto f atTop (𝓝 a)) : ∃ C, ∀ m, ‖f m‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.norm.bddAbove_range
  exact ⟨C, fun m => hC ⟨m, rfl⟩⟩

theorem lim_core (q : ℂ) (hq : ‖q‖ < 1) (w : ℕ → ℂ) (hw : Summable fun k => ‖w k‖) :
    Tendsto (fun n => ∑ k ∈ range (n + 1), w k * qb q (2 * n + 1) (n - k)) atTop
      (𝓝 (∑' k, w k * (∏' i : ℕ, (1 - q ^ (i + 1)))⁻¹)) := by
  set P := ∏' i : ℕ, (1 - q ^ (i + 1))
  have hP := pp_tendsto q hq
  have hPne := P_ne q hq
  have hI : Tendsto (fun m => (pp q m)⁻¹) atTop (𝓝 P⁻¹) := hP.inv₀ hPne
  obtain ⟨C1, hC1⟩ := bdd_of_tendsto hP
  obtain ⟨C2, hC2⟩ := bdd_of_tendsto hI
  have qbf : ∀ n k, k ≤ n → qb q (2 * n + 1) (n - k) =
      pp q (2 * n + 1) * (pp q (n - k))⁻¹ * (pp q (n + k + 1))⁻¹ := by
    intro n k hk
    have h := qb_closed q (2 * n + 1) (n - k) (by omega)
    rw [show 2 * n + 1 - (n - k) = n + k + 1 by omega] at h
    have a := pp_ne q hq (n - k); have b := pp_ne q hq (n + k + 1)
    rw [← h]; field_simp
  let f : ℕ → ℕ → ℂ := fun n k => if k ≤ n then w k * qb q (2 * n + 1) (n - k) else 0
  have hsum : ∀ n, ∑ k ∈ range (n + 1), w k * qb q (2 * n + 1) (n - k) = ∑' k, f n k := by
    intro n
    rw [tsum_eq_sum (s := range (n + 1))]
    · refine sum_congr rfl fun k hk => ?_
      have : k ≤ n := by have := mem_range.mp hk; omega
      simp [f, this]
    · intro k hk
      have : ¬ k ≤ n := by intro h; exact hk (mem_range.mpr (by omega))
      simp [f, this]
  simp_rw [hsum]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => ‖w k‖ * (C1 * C2 * C2))
    (hw.mul_right _) (fun k => ?_) (Eventually.of_forall fun n k => ?_)
  · have e : ∀ᶠ n in atTop, w k * (pp q (2 * n + 1) * (pp q (n - k))⁻¹ * (pp q (n + k + 1))⁻¹) =
        f n k := by
      filter_upwards [eventually_ge_atTop k] with n hn
      simp [f, hn, qbf n k hn]
    refine Tendsto.congr' e ?_
    have t1 : Tendsto (fun n => pp q (2 * n + 1)) atTop (𝓝 P) :=
      hP.comp (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
    have t2 : Tendsto (fun n => (pp q (n - k))⁻¹) atTop (𝓝 P⁻¹) :=
      hI.comp (tendsto_sub_atTop_nat k)
    have t3 : Tendsto (fun n => (pp q (n + k + 1))⁻¹) atTop (𝓝 P⁻¹) :=
      hI.comp (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
    have := ((t1.mul t2).mul t3).const_mul (w k)
    rwa [mul_inv_cancel₀ hPne, one_mul] at this
  · by_cases hk : k ≤ n
    · simp only [f, hk, if_true, norm_mul]
      rw [qbf n k hk, norm_mul, norm_mul]
      have a1 := hC1 (2 * n + 1); have a2 := hC2 (n - k); have a3 := hC2 (n + k + 1)
      have c1 := (norm_nonneg _).trans (hC1 0)
      have c2 := (norm_nonneg _).trans (hC2 0)
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul a1 a2 (norm_nonneg _) c1) a3
        (norm_nonneg _) (mul_nonneg c1 c2)) (norm_nonneg _)
    · simp only [f, hk, if_false, norm_zero]
      have c1 := (norm_nonneg _).trans (hC1 0)
      have c2 := (norm_nonneg _).trans (hC2 0)
      positivity

lemma tri_succ (m : ℕ) : tri (m + 1) = m * (m + 1) / 2 := by
  have := tri2 (m + 1)
  have h : m * (m + 1) = tri (m + 1) * 2 := by simp only [tri] at this ⊢; nlinarith
  rw [h, Nat.mul_div_cancel _ two_pos]

lemma le_tri (k : ℕ) : k ≤ tri (k + 1) := by simp [tri]

lemma sum_bound (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun k : ℕ => (2 * (k : ℝ) + 1) * r ^ k := by
  have a := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])
  have b := summable_geometric_of_lt_one h0 h1
  exact ((a.mul_left 2).add b).congr fun k => by simp only [pow_one]; ring

theorem J1 (q : ℂ) (hq : ‖q‖ < 1) : (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3 =
    ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) * q ^ (m * (m + 1) / 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0]
    · simp
    · intro m hm
      have : m * (m + 1) / 2 ≠ 0 := by rw [← tri_succ]; have := le_tri m; omega
      simp [zero_pow this]
  set P := ∏' i : ℕ, (1 - q ^ (i + 1))
  set w : ℕ → ℂ := fun k => (-1) ^ k * (2 * (k : ℂ) + 1) * q ^ tri (k + 1)
  have hw : Summable fun k => ‖w k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (sum_bound ‖q‖ (norm_nonneg _) hq)
    have e : ‖(2 * (k : ℂ) + 1)‖ = 2 * (k : ℝ) + 1 := by
      have : (2 * (k : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [w, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hq.le (le_tri k))
      (by positivity)
  have L1 := lim_core q hq w hw
  have L2 : Tendsto (fun n => ∑ k ∈ range (n + 1), w k * qb q (2 * n + 1) (n - k)) atTop
      (𝓝 (P ^ 2)) := by
    have := (pp_tendsto q hq).pow 2
    refine this.congr fun n => ?_
    rw [← finJ q hq0 (pp_ne q hq) n]
  have E := tendsto_nhds_unique L1 L2
  rw [tsum_mul_right] at E
  have hPne := P_ne q hq
  have : ∑' k, w k = P ^ 3 := by
    field_simp at E; rw [E]; ring
  rw [← this]
  congr 1; funext m; simp only [w, tri_succ]

theorem G1 (q : ℂ) (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2 / ∏' n : ℕ, (1 - q ^ (n + 1)) =
      ∑' k : ℕ, q ^ (k * (k + 1) / 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0]
    · simp
    · intro m hm
      have : m * (m + 1) / 2 ≠ 0 := by rw [← tri_succ]; have := le_tri m; omega
      simp [zero_pow this]
  set P := ∏' i : ℕ, (1 - q ^ (i + 1))
  have hs : Summable fun i : ℕ => ‖q ^ (i + 1)‖ := by
    simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
  have hQm : Multipliable fun i : ℕ => 1 + q ^ (i + 1) := multipliable_one_add_of_summable hs
  set Q := ∏' i : ℕ, (1 + q ^ (i + 1))
  set w : ℕ → ℂ := fun k => q ^ tri (k + 1)
  have hw : Summable fun k => ‖w k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one (norm_nonneg _) hq)
    simp only [w, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (le_tri k)
  have L1 := lim_core q hq w hw
  have L2 : Tendsto (fun n => ∑ k ∈ range (n + 1), w k * qb q (2 * n + 1) (n - k)) atTop
      (𝓝 (Q ^ 2)) := by
    have := (hQm.tendsto_prod_tprod_nat).pow 2
    refine this.congr fun n => ?_
    rw [← finG q hq0 (pp_ne q hq) n]
  have E := tendsto_nhds_unique L1 L2
  rw [tsum_mul_right] at E
  have hPne := P_ne q hq
  have hsplit : ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) = P * Q := by
    rw [← (ModularForm.multipliable_one_sub_pow hq).tprod_mul hQm]
    congr 1; funext n; ring
  have : ∑' k, w k = P * Q ^ 2 := by
    field_simp at E; rw [E]
  rw [hsplit]
  calc (P * Q) ^ 2 / P = P * Q ^ 2 := by field_simp
    _ = ∑' k : ℕ, q ^ (k * (k + 1) / 2) := by
      rw [← this]; congr 1; funext m; simp only [w, tri_succ]

end JTP


open Complex ModularForm
open scoped Real

namespace JTP

lemma tri_cast (m : ℕ) : (((m * (m + 1) / 2 : ℕ)) : ℂ) * 2 = m * (m + 1) := by
  have h : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  have : (m * (m + 1) / 2) * 2 = m * (m + 1) := Nat.div_mul_cancel h
  exact_mod_cast this

lemma qnorm (w : ℂ) (hw : 0 < w.im) : ‖cexp (2 * π * I * w)‖ < 1 := by
  rw [Complex.norm_exp]
  have : (2 * π * I * w).re = -(2 * π * w.im) := by simp [Complex.mul_re]
  rw [this, ← Real.exp_zero, Real.exp_lt_exp]; have := Real.pi_pos; nlinarith

lemma term (w : ℂ) (m : ℕ) :
    cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8)) =
      cexp (2 * π * I * w / 8) * cexp (2 * π * I * w) ^ (m * (m + 1) / 2) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have h := tri_cast m
  have : (((m * (m + 1) / 2 : ℕ)) : ℂ) = m * (m + 1) / 2 := by
    rw [eq_div_iff two_ne_zero]; exact h
  rw [this]; push_cast; ring

lemma pre (w : ℂ) : Function.Periodic.qParam 24 w ^ 3 = cexp (2 * π * I * w / 8) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem hJ_of
    (J1 : ∀ q : ℂ, ‖q‖ < 1 → (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3 =
      ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) * q ^ (m * (m + 1) / 2)) :
    ∀ w : ℂ, 0 < w.im → η w ^ 3 =
      ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) *
        cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8)) := by
  intro w hw
  rw [show (∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) *
        cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8))) = cexp (2 * π * I * w / 8) *
      ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) * cexp (2 * π * I * w) ^ (m * (m + 1) / 2) by
    rw [← tsum_mul_left]; congr 1; funext m; rw [term]; ring]
  rw [← J1 _ (qnorm w hw), ModularForm.eta, mul_pow, pre]
  simp_rw [eta_q_eq_pow]

theorem hG_of
    (G1 : ∀ q : ℂ, ‖q‖ < 1 → (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2 / ∏' n : ℕ, (1 - q ^ (n + 1)) =
      ∑' k : ℕ, q ^ (k * (k + 1) / 2)) :
    ∀ w : ℂ, 0 < w.im → η (2 * w) ^ 2 / η w =
      ∑' k : ℕ, cexp (2 * π * I * w * (((2 * k + 1 : ℕ) : ℂ) ^ 2 / 8)) := by
  intro w hw
  simp_rw [term]
  rw [tsum_mul_left, ← G1 _ (qnorm w hw), ModularForm.eta, ModularForm.eta]
  simp_rw [eta_q_eq_pow]
  have e2 : cexp (2 * π * I * (2 * w)) = cexp (2 * π * I * w) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Function.Periodic.qParam 24 (2 * w) ^ 2 = cexp (2 * π * I * w / 8) * Function.Periodic.qParam 24 w := by
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hq : Function.Periodic.qParam 24 w ≠ 0 := Complex.exp_ne_zero _
  rw [e2, mul_pow, e3]
  field_simp

end JTP

namespace JTP
open Complex ModularForm
open scoped Real

/-- (J), exactly the hypothesis hJ of ThetaEta.f32_eq_theta. -/
theorem hJ_final : ∀ w : ℂ, 0 < w.im → η w ^ 3 =
    ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) *
      cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8)) :=
  hJ_of J1

/-- (G), exactly the hypothesis hG of ThetaEta.f32_eq_theta. -/
theorem hG_final : ∀ w : ℂ, 0 < w.im → η (2 * w) ^ 2 / η w =
    ∑' k : ℕ, cexp (2 * π * I * w * (((2 * k + 1 : ℕ) : ℂ) ^ 2 / 8)) :=
  hG_of G1

end JTP


/-!
# THE theta-eta wall, reduced to two classical one-variable identities (/solve#2 step 5, Claude Opus 5.5)

f32 = η(4z)²η(8z)² = η(4z)³ · (η(8z)²/η(4z)).  With
  (J) Jacobi:  η(w)³        = Σ_m (−1)^m (2m+1) e(w(2m+1)²/8)
  (G) Gauss:   η(2w)²/η(w)  = Σ_k e(w(2k+1)²/8)
at w = 4z, the product is the Gaussian theta double sum
  f32(z) = Σ_{m,k} (−1)^m (2m+1) e(z((2m+1)² + (2k+1)²)/2),
whose coefficients equal a_n(E32) (numerically pinned: 0 mismatches to n = 3000 against PARI ellan,
sign-flipped control 348 mismatches). Summability is PROVED here; (J) and (G) are the named inputs.
-/

open Complex ModularForm
open scoped Real

namespace ThetaEta

noncomputable def f32 (z : ℂ) : ℂ := η (4 * z) ^ 2 * η (8 * z) ^ 2

noncomputable def tJ (z : ℂ) (m : ℕ) : ℂ :=
  ((-1 : ℂ) ^ m * (2 * m + 1)) * cexp (2 * π * I * z * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 2))
noncomputable def tG (z : ℂ) (k : ℕ) : ℂ :=
  cexp (2 * π * I * z * (((2 * k + 1 : ℕ) : ℂ) ^ 2 / 2))

theorem norm_e (z : ℂ) (n : ℕ) :
    ‖cexp (2 * π * I * z * (((n : ℕ) : ℂ) ^ 2 / 2))‖ = Real.exp (-π * z.im) ^ (n ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  have : (2 * π * I * z * (((n : ℕ) : ℂ) ^ 2 / 2)) = (π * (n : ℝ) ^ 2 : ℝ) * (I * z) := by
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]
  simp [Complex.mul_re]
  push_cast; ring

theorem r_lt (z : ℂ) (hz : 0 < z.im) : Real.exp (-π * z.im) < 1 := by
  rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

theorem pow_sq_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (m : ℕ) : r ^ ((2 * m + 1) ^ 2) ≤ r ^ m :=
  pow_le_pow_of_le_one h0 h1 (by nlinarith)

theorem summable_tG (z : ℂ) (hz : 0 < z.im) : Summable (fun k => ‖tG z k‖) := by
  set r := Real.exp (-π * z.im)
  have h0 : 0 ≤ r := (Real.exp_pos _).le
  have h1 := r_lt z hz
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one h0 h1)
  rw [tG, norm_e]; exact pow_sq_le r h0 h1.le k

theorem summable_tJ (z : ℂ) (hz : 0 < z.im) : Summable (fun m => ‖tJ z m‖) := by
  set r := Real.exp (-π * z.im)
  have h0 : 0 ≤ r := (Real.exp_pos _).le
  have h1 := r_lt z hz
  have hs : Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * r ^ m) := by
    have a := summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
    have b := summable_geometric_of_lt_one h0 h1
    have := (a.mul_left 2).add b
    refine this.congr (fun m => ?_); simp; ring
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hs
  rw [tJ, norm_mul, norm_e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have e : ‖(2 * (m : ℂ) + 1)‖ = 2 * (m : ℝ) + 1 := by
    have : (2 * (m : ℂ) + 1) = ((2 * (m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_sq_le r h0 h1.le m) (by positivity)

/-- **f32 is the Gaussian theta double sum**, given Jacobi (J) and Gauss (G). -/
theorem f32_eq_theta
    (hJ : ∀ w : ℂ, 0 < w.im → η w ^ 3 =
      ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) * cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8)))
    (hG : ∀ w : ℂ, 0 < w.im → η (2 * w) ^ 2 / η w =
      ∑' k : ℕ, cexp (2 * π * I * w * (((2 * k + 1 : ℕ) : ℂ) ^ 2 / 8)))
    (z : ℂ) (hz : 0 < z.im) :
    f32 z = ∑' p : ℕ × ℕ, tJ z p.1 * tG z p.2 := by
  have h4 : 0 < (4 * z).im := by simp; linarith
  have hne : η (4 * z) ≠ 0 := eta_ne_zero h4
  have hJ4 := hJ (4 * z) h4
  have hG4 := hG (4 * z) h4
  have e8 : (2 * (4 * z)) = 8 * z := by ring
  rw [e8] at hG4
  have hJ' : η (4 * z) ^ 3 = ∑' m, tJ z m := by
    rw [hJ4]; congr 1; funext m; unfold tJ; congr 2; ring
  have hG' : η (8 * z) ^ 2 / η (4 * z) = ∑' k, tG z k := by
    rw [hG4]; congr 1; funext k; unfold tG; congr 1; ring
  have hsplit : f32 z = η (4 * z) ^ 3 * (η (8 * z) ^ 2 / η (4 * z)) := by
    unfold f32; field_simp
  rw [hsplit, hJ', hG', tsum_mul_tsum_of_summable_norm (summable_tJ z hz) (summable_tG z hz)]

end ThetaEta


/-! ## /solve#2 step 7 round 1: f32 = the Gaussian theta double sum, UNCONDITIONALLY
(Jacobi J and Gauss G discharged by JTP.hJ_final / JTP.hG_final, CLEAN). -/

theorem f32_eq_theta_uncond (z : ℂ) (hz : 0 < z.im) :
    ThetaEta.f32 z = ∑' p : ℕ × ℕ, ThetaEta.tJ z p.1 * ThetaEta.tG z p.2 :=
  ThetaEta.f32_eq_theta JTP.hJ_final JTP.hG_final z hz


/-! ## /solve#2 step 7: THE OPEN LEMMA f32_coeff_eq_E32, attacked as a general theorem.
f32 = Σ_{n≥1} a_n qⁿ for ANY coefficients a_n equal to the theta fiber sums
fib n = Σ_{(m,k) : 2(m²+m+k²+k)+1 = n} (−1)^m (2m+1).
Analysis is now COMPLETE (Jacobi + Gauss + regrouping, all CLEAN); the one remaining input is the
arithmetic identity a_n(E32) = fib n (numerically 0 mismatches to n = 3000 vs PARI ellan). -/

namespace F32Q
open ThetaEta

def ex (p : ℕ × ℕ) : ℕ := 2 * (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2) + 1
noncomputable def wt (p : ℕ × ℕ) : ℂ := (-1 : ℂ) ^ p.1 * (2 * p.1 + 1)
noncomputable def qe (n : ℕ) (z : ℂ) : ℂ := cexp (2 * π * I * n * z)
noncomputable def fib (n : ℕ) : ℂ := ∑' p : ex ⁻¹' {n}, wt p

theorem term_eq (z : ℂ) (p : ℕ × ℕ) : tJ z p.1 * tG z p.2 = wt p * qe (ex p) z := by
  unfold tJ tG wt qe ex
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem hasSum_theta (z : ℂ) (hz : 0 < z.im) :
    HasSum (fun p : ℕ × ℕ => wt p * qe (ex p) z) (ThetaEta.f32 z) := by
  have hs : Summable (fun p : ℕ × ℕ => ‖tJ z p.1 * tG z p.2‖) := by
    have := Summable.mul_norm (summable_tJ z hz) (summable_tG z hz)
    refine this.congr (fun p => ?_)
    rw [norm_mul]
  have h := (Summable.of_norm hs).hasSum
  rw [← f32_eq_theta_uncond z hz] at h
  have e : (fun p : ℕ × ℕ => wt p * qe (ex p) z) = (fun p : ℕ × ℕ => tJ z p.1 * tG z p.2) :=
    funext (fun p => (term_eq z p).symm)
  rw [e]
  exact h

/-- **THE OPEN LEMMA, general form**: f32's q-expansion from fiber coefficients. -/
theorem f32_qexp_of_fiber (a : ℕ → ℂ) (ha : ∀ n, 1 ≤ n → a n = fib n) (z : ℂ) (hz : 0 < z.im) :
    HasSum (fun k : ℕ => a (k + 1) * qe (k + 1) z) (ThetaEta.f32 z) := by
  have h := (hasSum_theta z hz).tsum_fiberwise ex
  have hfib : ∀ n, (∑' b : ex ⁻¹' {n}, wt b * qe (ex b) z) = fib n * qe n z := by
    intro n
    have hc : ∀ b : ex ⁻¹' {n}, wt b * qe (ex b) z = wt b * qe n z := by
      intro b
      have hb : ex b = n := b.2
      rw [hb]
    rw [tsum_congr hc, tsum_mul_right]
    rfl
  have h' : HasSum (fun n => fib n * qe n z) (ThetaEta.f32 z) := by
    have e : (fun n => fib n * qe n z) = (fun n => ∑' b : ex ⁻¹' {n}, wt b * qe (ex b) z) :=
      funext (fun n => (hfib n).symm)
    rw [e]
    exact h
  have h0 : fib 0 * qe 0 z = 0 := by
    haveI : IsEmpty (ex ⁻¹' {0}) := ⟨fun b => by
      have hb : ex b = 0 := b.2
      simp [ex] at hb⟩
    unfold fib
    rw [tsum_empty, zero_mul]
  have h1 := (hasSum_nat_add_iff' 1).mpr h'
  simp only [Finset.sum_range_one, h0, sub_zero] at h1
  have e : (fun k : ℕ => a (k + 1) * qe (k + 1) z) = (fun k : ℕ => fib (k + 1) * qe (k + 1) z) :=
    funext (fun k => by rw [ha (k + 1) (by omega)])
  rw [e]
  exact h1

end F32Q

#print axioms F32Q.f32_qexp_of_fiber
