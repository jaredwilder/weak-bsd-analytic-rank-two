import FormalConjectures.Millennium.BSD
/-! /solve step 9 (/jspace): the SHIFTED lattice summability (the non-degenerate case, e.g. b = 1/4 for
y² = x³ - x): for |a|,|b| ≤ 1/2 and σ > 3/2, Σ |m+b| / ((n+a)²+(m+b)²)^σ converges. -/

lemma sup_norm_le_two_sqrt {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) (x : Fin 2 → ℤ) :
    ‖x‖ ≤ 2 * Real.sqrt (((x 0 : ℝ) + a) ^ 2 + ((x 1 : ℝ) + b) ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  rw [Int.norm_eq_abs]
  have key : ∀ (k : ℤ) (c : ℝ), |c| ≤ 1 / 2 → |(k : ℝ)| ≤ 2 * |(k : ℝ) + c| := by
    intro k c hc
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have := abs_sub_abs_le_abs_sub (k : ℝ) (-c)
      rw [sub_neg_eq_add, abs_neg] at this
      linarith
  have s0 : |((x 0 : ℝ) + a)| ≤ Real.sqrt (((x 0 : ℝ) + a) ^ 2 + ((x 1 : ℝ) + b) ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg ((x 1 : ℝ) + b)])
  have s1 : |((x 1 : ℝ) + b)| ≤ Real.sqrt (((x 0 : ℝ) + a) ^ 2 + ((x 1 : ℝ) + b) ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg ((x 0 : ℝ) + a)])
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; have := key (x 0) a ha; push_cast at this ⊢; linarith
  · simp only [Fin.mk_one, Fin.isValue]; have := key (x 1) b hb; push_cast at this ⊢; linarith

theorem cm_summable_shifted {a b σ : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) (hσ : 3 / 2 < σ) :
    Summable fun x : Fin 2 → ℤ =>
      |(x 1 : ℝ) + b| / (((x 0 : ℝ) + a) ^ 2 + ((x 1 : ℝ) + b) ^ 2) ^ σ := by
  have hk : 2 < 2 * σ - 1 := by linarith
  refine Summable.of_norm_bounded_eventually
    ((EisensteinSeries.summable_one_div_norm_rpow hk).mul_left (2 ^ (2 * σ - 1))) ?_
  have hfin : ({0} : Set (Fin 2 → ℤ)).Finite := Set.finite_singleton 0
  filter_upwards [hfin.compl_mem_cofinite] with x hx
  have hx0 : x ≠ 0 := by simpa using hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set p : ℝ := ((x 0 : ℝ) + a) ^ 2 + ((x 1 : ℝ) + b) ^ 2 with hp_def
  have hsq : ‖x‖ ≤ 2 * Real.sqrt p := sup_norm_le_two_sqrt ha hb x
  have hp : 0 < p := by
    have : 0 < Real.sqrt p := by linarith
    exact Real.sqrt_pos.mp this
  have hy : |(x 1 : ℝ) + b| ≤ Real.sqrt p := Real.abs_le_sqrt (by nlinarith [sq_nonneg ((x 0 : ℝ) + a)])
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc |(x 1 : ℝ) + b| / p ^ σ ≤ Real.sqrt p / p ^ σ :=
        div_le_div_of_nonneg_right hy (by positivity)
    _ = (Real.sqrt p) ^ (-(2 * σ - 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, div_eq_mul_inv, ← Real.rpow_neg hp.le,
          ← Real.rpow_add hp]; congr 1; ring
    _ ≤ (‖x‖ / 2) ^ (-(2 * σ - 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = 2 ^ (2 * σ - 1) * ‖x‖ ^ (-(2 * σ - 1)) := by
        rw [Real.div_rpow hn.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        field_simp
/-! /solve#2 step 17 (/jspace): the Hecke coefficient c(n) = Σ_{a²+b²=n, a odd, b even, a+b ≡ 1 (4)} a of y² = x³ - x:
c(even) = 0 in general (matches the peer's a(2^k) = 0), c(1) = 1, multiplicativity and p≡3 prime-square checks. -/

def hc (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

theorem hc_even {n : ℕ} (hn : Even n) : hc n = 0 := by
  unfold hc
  rw [Finset.sum_eq_zero]
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨-, hsq, ha, hb, -⟩ := hab
  exfalso
  have hao : Odd ab.1 := Int.odd_iff.mpr ha
  have hbe : Even ab.2 := Int.even_iff.mpr hb
  have hodd : Odd (ab.1 ^ 2 + ab.2 ^ 2) := (hao.pow).add_even (hbe.pow_of_ne_zero (by norm_num))
  rw [hsq] at hodd
  exact (Int.not_even_iff_odd.mpr hodd) (by exact_mod_cast hn)

theorem hc_one : hc 1 = 1 := by decide

set_option maxRecDepth 400000 in
theorem hc_checks : hc 9 = -3 ∧ hc 3 = 0 ∧ hc 5 = -2 ∧ hc 15 = hc 3 * hc 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
/-! /solve#2 step 18 (/thinkbigger): the NORMALIZATION ENGINE for the Hecke character of y² = x³ - x.
For a + bi with odd norm (a + b odd), EXACTLY ONE of its four unit rotations
a+bi, i(a+bi) = -b+ai, -(a+bi), -i(a+bi) = b-ai is normalized (≡ 1 mod 2+2i: x odd, y even, x+y ≡ 1 mod 4). -/

def Normd (x y : ℤ) : Prop := x % 2 = 1 ∧ y % 2 = 0 ∧ (x + y) % 4 = 1

instance (x y : ℤ) : Decidable (Normd x y) := by unfold Normd; infer_instance

theorem exists_normalized_rotation (a b : ℤ) (h : (a + b) % 2 = 1) :
    Normd a b ∨ Normd (-b) a ∨ Normd (-a) (-b) ∨ Normd b (-a) := by
  unfold Normd; omega

theorem normalized_rotation_unique (a b : ℤ) :
    ¬ (Normd a b ∧ Normd (-b) a) ∧ ¬ (Normd a b ∧ Normd (-a) (-b)) ∧ ¬ (Normd a b ∧ Normd b (-a)) ∧
    ¬ (Normd (-b) a ∧ Normd (-a) (-b)) ∧ ¬ (Normd (-b) a ∧ Normd b (-a)) ∧
    ¬ (Normd (-a) (-b) ∧ Normd b (-a)) := by
  unfold Normd; omega

/-- closure: the product of two normalized Gaussian integers is normalized
((a+bi)(c+di) = (ac - bd) + (ad + bc) i). -/
def NormdZ (x y : ZMod 4) : Prop := (x = 1 ∧ y = 0) ∨ (x = 3 ∧ y = 2)

instance (x y : ZMod 4) : Decidable (NormdZ x y) := by unfold NormdZ; infer_instance

lemma cast4 (x : ℤ) : (x : ZMod 4) = ((x % 4 : ℤ) : ZMod 4) := by
  have h := ZMod.intCast_mod x 4
  push_cast at h
  exact h.symm

lemma normd_iff (x y : ℤ) : Normd x y ↔ NormdZ (x : ZMod 4) (y : ZMod 4) := by
  have e1 : Normd x y ↔ (x % 4 = 1 ∧ y % 4 = 0) ∨ (x % 4 = 3 ∧ y % 4 = 2) := by unfold Normd; omega
  rw [e1, cast4 x, cast4 y]
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] <;> decide

lemma normdZ_mul : ∀ a b c d : ZMod 4, NormdZ a b → NormdZ c d → NormdZ (a * c - b * d) (a * d + b * c) := by
  decide

theorem normalized_mul {a b c d : ℤ} (h1 : Normd a b) (h2 : Normd c d) : Normd (a * c - b * d) (a * d + b * c) := by
  rw [normd_iff] at *
  push_cast
  exact normdZ_mul _ _ _ _ h1 h2
/-! /solve#2 step 20 (/thinkbigger): INERT PRIMES. For a prime p ≡ 3 mod 4, p ∣ a² + b² forces p ∣ a and p ∣ b
(−1 is a non-square mod p). So every Gaussian norm p^k is p^(k/2)·unit, and the Hecke coefficient at p^k is
forced, with no ideal theory. -/

theorem inert_dvd {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) {a b : ℤ} (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have hz : ((a : ZMod p)) ^ 2 + ((b : ZMod p)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) p).mpr h
    push_cast at this; exact this
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    apply hns
    refine ⟨(a : ZMod p) / (b : ZMod p), ?_⟩
    field_simp
    linear_combination -hz
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz; simpa using hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

/-! KBK round 1: INERT-PRIME RECURSION for the Hecke coefficient of y² = x³ - x.
p ≡ 3 mod 4: hc(p^(k+2)) = -p · hc(p^k), hc(p) = 0, hence hc(p^(2j)) = (-p)^j, hc(p^(2j+1)) = 0
(= the Euler recursion x(p^(k+2)) = a_p x(p^(k+1)) - p x(p^k) with a_p = 0). -/

def hcS (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)

lemma hc_def (n : ℕ) : hc n = (hcS n).sum (fun ab => ab.1) := rfl

lemma bound_of_sq {a b n : ℤ} (h : a ^ 2 + b ^ 2 = n) : -n ≤ a ∧ a ≤ n := by
  have hb := sq_nonneg b
  constructor
  · rcases le_or_gt 0 a with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ -a) (by omega : (0:ℤ) ≤ -a - 1)]
  · rcases le_or_gt a 0 with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ a) (by omega : (0:ℤ) ≤ a - 1)]

lemma mem_hcS (n : ℕ) (ab : ℤ × ℤ) :
    ab ∈ hcS n ↔ ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ Normd ab.1 ab.2 := by
  unfold hcS Normd
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h, hn⟩
    have h1 := bound_of_sq h
    have h2 := bound_of_sq (show ab.2 ^ 2 + ab.1 ^ 2 = (n:ℤ) by linarith)
    exact ⟨⟨h1, h2⟩, h, hn⟩

lemma normd_neg_mul {P a b : ℤ} (hP : P % 4 = 3) : Normd (P * a) (P * b) ↔ Normd (-a) (-b) := by
  rw [normd_iff, normd_iff]
  have hc4 : (P : ZMod 4) = -1 := by rw [cast4 P, hP]; decide
  push_cast
  rw [hc4, neg_one_mul, neg_one_mul]

lemma inert_split {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) (k : ℕ) {a b : ℤ}
    (h : a ^ 2 + b ^ 2 = (p:ℤ) ^ (k + 2)) :
    ∃ a' b', a = p * a' ∧ b = p * b' ∧ a' ^ 2 + b' ^ 2 = (p:ℤ) ^ k := by
  have hd : (p:ℤ) ∣ a ^ 2 + b ^ 2 := by rw [h]; exact dvd_pow_self _ (by omega)
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := inert_dvd h3 hd
  refine ⟨a', b', rfl, rfl, ?_⟩
  have hp2 : (p:ℤ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  apply mul_left_cancel₀ hp2
  rw [pow_add] at h
  linear_combination h

theorem hc_inert_step {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) (k : ℕ) :
    hc (p ^ (k + 2)) = -(p : ℤ) * hc (p ^ k) := by
  have hP : (p : ℤ) % 4 = 3 := by omega
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [hc_def, hc_def, Finset.mul_sum]
  apply Finset.sum_nbij' (fun ab : ℤ × ℤ => (-(ab.1 / (p:ℤ)), -(ab.2 / (p:ℤ)))) (fun ab : ℤ × ℤ => (-(p:ℤ) * ab.1, -(p:ℤ) * ab.2))
  · rintro ⟨a, b⟩ hab
    rw [mem_hcS] at hab
    rw [mem_hcS]
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert_split h3 k h
    dsimp only at hn ⊢
    rw [Int.mul_ediv_cancel_left _ hp0, Int.mul_ediv_cancel_left _ hp0]
    push_cast
    exact ⟨by linear_combination h', (normd_neg_mul hP).mp hn⟩
  · rintro ⟨a, b⟩ hab
    rw [mem_hcS] at hab
    rw [mem_hcS]
    obtain ⟨h, hn⟩ := hab
    push_cast at h ⊢
    dsimp only at hn ⊢
    refine ⟨by linear_combination (p:ℤ) ^ 2 * h, ?_⟩
    have e1 : -(p:ℤ) * a = p * (-a) := by ring
    have e2 : -(p:ℤ) * b = p * (-b) := by ring
    rw [e1, e2, normd_neg_mul hP, neg_neg, neg_neg]
    exact hn
  · rintro ⟨a, b⟩ hab
    rw [mem_hcS] at hab
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert_split h3 k h
    simp only [Int.mul_ediv_cancel_left _ hp0, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨a, b⟩ hab
    have e1 : -(p:ℤ) * a = p * (-a) := by ring
    have e2 : -(p:ℤ) * b = p * (-b) := by ring
    simp only [e1, e2, Int.mul_ediv_cancel_left _ hp0, neg_neg]
  · rintro ⟨a, b⟩ hab
    rw [mem_hcS] at hab
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert_split h3 k h
    simp only [Int.mul_ediv_cancel_left _ hp0]
    ring

theorem hc_inert_prime {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) : hc p = 0 := by
  rw [hc_def]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  exfalso
  rw [mem_hcS] at hab
  obtain ⟨h, -⟩ := hab
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := inert_dvd h3 (a := a) (b := b) (by rw [h])
  have h2 : (p:ℤ) * (p * (a' ^ 2 + b' ^ 2)) = p * 1 := by dsimp only at h; linear_combination h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h3' : (p:ℤ) * (a' ^ 2 + b' ^ 2) = 1 := mul_left_cancel₀ hp0 h2
  have : (p:ℤ) ∣ 1 := ⟨_, h3'.symm⟩
  have hp1 : (p:ℤ) ≤ 1 := Int.le_of_dvd one_pos this
  have := hp.out.two_le
  omega

theorem hc_inert_pow {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) (j : ℕ) :
    hc (p ^ (2 * j)) = (-(p:ℤ)) ^ j ∧ hc (p ^ (2 * j + 1)) = 0 := by
  induction j with
  | zero => exact ⟨by simpa using hc_one, by simpa using hc_inert_prime h3⟩
  | succ j ih =>
    have e1 : 2 * (j + 1) = 2 * j + 2 := by ring
    have e2 : 2 * j + 2 + 1 = (2 * j + 1) + 2 := by ring
    rw [e1, e2, hc_inert_step h3, hc_inert_step h3, ih.1, ih.2]
    constructor <;> ring

#print axioms hc_inert_step
#print axioms hc_inert_pow

/- /solve#3 kbk r1: each NORM FIBER of the normalized lattice sum is exactly the Dirichlet term hc(n)/n^s. -/
noncomputable def latF (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if Normd ab.1 ab.2 then (ab.1 : ℂ) / (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ) : ℂ)) ^ s else 0

def latN (ab : ℤ × ℤ) : ℕ := (ab.1 ^ 2 + ab.2 ^ 2).toNat

lemma latN_eq {ab : ℤ × ℤ} {n : ℕ} : latN ab = n ↔ ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) := by
  unfold latN
  have h0 := add_nonneg (sq_nonneg ab.1) (sq_nonneg ab.2)
  generalize ab.1 ^ 2 + ab.2 ^ 2 = t at *
  omega

theorem fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), latF s b = LSeries.term (fun m => (hc m : ℂ)) s n := by
  rw [tsum_subtype (latN ⁻¹' {n}) (latF s)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (latF s) b
        = ∑ b ∈ hcS n, (b.1 : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold latF
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((hc n : ℤ) : ℂ) = ∑ b ∈ hcS n, (b.1 : ℂ) := by rw [hc_def, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      have h0 : hc 0 = 0 := hc_even (by decide)
      rw [← hc', h0]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold latF
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

#print axioms fiber_tsum

/- /solve#3 step 17 (/jspace): WALL B SUMMABILITY - the normalized lattice sum latF converges absolutely for
   Re s > 3/2, from the unshifted s15 bound. -/
theorem latF_summable {s : ℂ} (hs : 3 / 2 < s.re) : Summable (latF s) := by
  have h15 := cm_summable_shifted (a := 0) (b := 0) (by norm_num) (by norm_num) hs
  have h2 := ((finTwoArrowEquiv ℤ).symm.summable_iff.mpr h15).comp_injective Prod.swap_injective
  refine Summable.of_norm_bounded h2 (fun ab => ?_)
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, add_zero]
  unfold latF
  split_ifs with hN
  · have hA : ab.1 ≠ 0 := by
      intro h0; unfold Normd at hN; rw [h0] at hN; simp at hN
    have hpos : (0 : ℝ) < (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 := by
      have : (0 : ℝ) < (ab.1 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (ab.2 : ℝ)]
    have hc : (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℂ) = (((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.norm_intCast]
    rw [add_comm ((ab.2 : ℝ) ^ 2)]
  · simp only [norm_zero]
    positivity

#print axioms latF_summable

/- /solve#3 step 18 (/thinkbigger): the Hecke L-series converges ABSOLUTELY on Re s > 3/2 (fiberwise norm
   bound by the lattice), so its abscissa of absolute convergence is ≤ 3/2 - x5's last analytic hypothesis. -/
theorem hc_LSeriesSummable {s : ℂ} (hs : 3 / 2 < s.re) : LSeriesSummable (fun n => (hc n : ℂ)) s := by
  have hn := (latF_summable hs).norm
  have hf := hn.hasSum.tsum_fiberwise latN
  refine Summable.of_norm_bounded hf.summable (fun n => ?_)
  rw [← fiber_tsum]
  exact norm_tsum_le_tsum_norm (hn.subtype _)

theorem hc_abscissa :
    LSeries.abscissaOfAbsConv (fun n => (hc n : ℂ)) ≤ ((3 / 2 : ℝ) : EReal) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (fun y hy => hc_LSeriesSummable (by simpa using hy))

#print axioms hc_abscissa

/- /solve#4 step 12 (/thinkbigger): WALL B GLUE - the normalized lattice is the disjoint union of the two
   theta-kernel index sets (A,B) = (4m+1, 4n) and (4m-1, 4n+2); HasSums on the halves give HasSum (latF s). -/
def g1 (nm : ℤ × ℤ) : ℤ × ℤ := (4 * nm.2 + 1, 4 * nm.1)
def g2 (nm : ℤ × ℤ) : ℤ × ℤ := (4 * nm.2 - 1, 4 * nm.1 + 2)

lemma g1_inj : Function.Injective g1 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [g1, Prod.mk.injEq] at h
  ext <;> simp <;> omega

lemma g2_inj : Function.Injective g2 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [g2, Prod.mk.injEq] at h
  ext <;> simp <;> omega

lemma normd_mem_ranges {x : ℤ × ℤ} (hN : Normd x.1 x.2) : x ∈ Set.range g1 ∨ x ∈ Set.range g2 := by
  unfold Normd at hN
  rcases (show x.2 % 4 = 0 ∨ x.2 % 4 = 2 by omega) with h | h
  · left
    refine ⟨(x.2 / 4, (x.1 - 1) / 4), ?_⟩
    simp only [g1]; ext <;> simp <;> omega
  · right
    refine ⟨((x.2 - 2) / 4, (x.1 + 1) / 4), ?_⟩
    simp only [g2]; ext <;> simp <;> omega

lemma ranges_disjoint {x : ℤ × ℤ} (h1 : x ∈ Set.range g1) (h2 : x ∈ Set.range g2) : False := by
  obtain ⟨⟨a, b⟩, rfl⟩ := h1
  obtain ⟨⟨c, d⟩, h⟩ := h2
  simp only [g1, g2, Prod.mk.injEq] at h
  omega

theorem latF_hasSum_of_parts {s a b : ℂ} (h1 : HasSum (latF s ∘ g1) a) (h2 : HasSum (latF s ∘ g2) b) :
    HasSum (latF s) (a + b) := by
  have hf : latF s = (Set.range g1).indicator (latF s) + (Set.range g2).indicator (latF s) := by
    funext x
    simp only [Pi.add_apply]
    by_cases hx1 : x ∈ Set.range g1
    · have hx2 : x ∉ Set.range g2 := fun h => ranges_disjoint hx1 h
      simp [Set.indicator, hx1, hx2]
    · by_cases hx2 : x ∈ Set.range g2
      · simp [Set.indicator, hx1, hx2]
      · have hN : ¬ Normd x.1 x.2 := fun hN => by
          rcases normd_mem_ranges hN with h | h
          · exact hx1 h
          · exact hx2 h
        simp [Set.indicator, hx1, hx2, latF, hN]
  have e1 : HasSum ((Set.range g1).indicator (latF s)) a := by
    rw [← g1_inj.hasSum_iff (fun x hx => by simp [Set.indicator, hx])]
    convert h1 using 1
    funext nm
    simp [Set.indicator]
  have e2 : HasSum ((Set.range g2).indicator (latF s)) b := by
    rw [← g2_inj.hasSum_iff (fun x hx => by simp [Set.indicator, hx])]
    convert h2 using 1
    funext nm
    simp [Set.indicator]
  rw [hf]
  exact e1.add e2

#print axioms latF_hasSum_of_parts
