import FormalConjectures.Millennium.BSD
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

/-! /solve#2 step 19 (/kbk rapid r1): the normalization engine on Mathlib's GaussianInt (ℤ[i] = Zsqrtd (-1)). -/
#check @GaussianInt
#check @Zsqrtd.norm_mul
#check @Zsqrtd.norm_def
#check @GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime
#check (inferInstance : EuclideanDomain GaussianInt)
#check (inferInstance : UniqueFactorizationMonoid GaussianInt)

/-- normalized Gaussian integer: ≡ 1 mod (2 + 2i) -/
def NormdG (z : GaussianInt) : Prop := Normd z.re z.im

theorem normdG_mul {z w : GaussianInt} (hz : NormdG z) (hw : NormdG w) : NormdG (z * w) := by
  unfold NormdG at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  have := normalized_mul hz hw
  convert this using 2 <;> ring

theorem normG_mul (z w : GaussianInt) : Zsqrtd.norm (z * w) = Zsqrtd.norm z * Zsqrtd.norm w := Zsqrtd.norm_mul z w

/-- the Hecke character value of a normalized element is the element itself; its real part is the coefficient's
contribution, and the character is multiplicative on normalized elements (closure + norm multiplicativity). -/
theorem normdG_one : NormdG 1 := by unfold NormdG Normd; decide

/- /solve#3 step 12 (/thinkbigger): hc LIVES IN ℤ[i] - hc n is the sum of Re z over normalized Gaussian
   integers of norm n (the UFD's home), with the map injective and every image normalized of norm n. -/
def toG (ab : ℤ × ℤ) : GaussianInt := ⟨ab.1, ab.2⟩

lemma toG_injective : Function.Injective toG := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [toG, Zsqrtd.mk.injEq] at h
  rw [h.1, h.2]

def gaussS (n : ℕ) : Finset GaussianInt := (hcS n).image toG

theorem hc_eq_gauss (n : ℕ) : hc n = (gaussS n).sum (fun z => z.re) := by
  rw [hc_def, gaussS, Finset.sum_image (fun x _ y _ h => toG_injective h)]
  rfl

theorem gaussS_spec {n : ℕ} {z : GaussianInt} (hz : z ∈ gaussS n) :
    Zsqrtd.norm z = n ∧ NormdG z := by
  rw [gaussS, Finset.mem_image] at hz
  obtain ⟨ab, hab, rfl⟩ := hz
  rw [mem_hcS] at hab
  refine ⟨?_, hab.2⟩
  rw [Zsqrtd.norm_def]
  simp only [toG]
  linear_combination hab.1

#print axioms hc_eq_gauss
#print axioms gaussS_spec

/- /solve#3 kbk r1 (step 13): UNIQUENESS CORE - a normalized element times a unit is normalized only for the
   unit 1. This is what makes normalized factorizations in ℤ[i] unique (multiplicativity of hc). -/
lemma normdG_unit_eq_one {u w : GaussianInt} (hu : NormdG u) (huw : NormdG (u * w))
    (hw : Zsqrtd.norm w = 1) : w = 1 := by
  obtain ⟨x, y⟩ := w
  obtain ⟨a, b⟩ := u
  rw [Zsqrtd.norm_def] at hw
  simp only at hw
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
  unfold NormdG at hu huw
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at huw
  simp only at hu huw
  unfold Normd at hu huw
  interval_cases x <;> interval_cases y <;> first
    | rfl
    | (exfalso; ring_nf at huw; omega)
    | (exfalso; norm_num at hw)
    | (exfalso; simp only [mul_neg, mul_one, mul_zero, neg_mul, one_mul, zero_mul, add_zero, zero_add, sub_zero, neg_zero, neg_neg] at huw; omega)

#print axioms normdG_unit_eq_one

/- /solve#3 step 14 (/thinkbigger): COPRIME NORMS => COPRIME GAUSSIAN INTEGERS (Bezout through u·ū = N u),
   so u ∣ u'v' with N u, N v' coprime forces u ∣ u' - the divisibility step of hc multiplicativity. -/
theorem isCoprime_of_norm_coprime {u v : GaussianInt}
    (h : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v)) : IsCoprime u v := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨(a : GaussianInt) * star u, (b : GaussianInt) * star v, ?_⟩
  have h1 := Zsqrtd.norm_eq_mul_conj u
  have h2 := Zsqrtd.norm_eq_mul_conj v
  have h3 : ((a * Zsqrtd.norm u + b * Zsqrtd.norm v : ℤ) : GaussianInt) = 1 := by rw [hab]; simp
  push_cast at h3
  rw [h1, h2] at h3
  linear_combination h3

theorem dvd_of_dvd_mul_coprime_norm {u u' v' : GaussianInt} (h : u ∣ u' * v')
    (hc : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v')) : u ∣ u' :=
  (isCoprime_of_norm_coprime hc).dvd_of_dvd_mul_right h

#print axioms dvd_of_dvd_mul_coprime_norm

/- /solve#3 step 15 (/jspace): NORMALIZED FACTORIZATION IS UNIQUE across coprime norms - the injective half of
   hc multiplicativity: u v = u' v' with u,u' ∈ gaussS m, v,v' ∈ gaussS n, gcd(m,n)=1 ⇒ u = u', v = v'. -/
lemma gauss_ne_zero_of_normd {z : GaussianInt} (hz : NormdG z) : z ≠ 0 := by
  rintro rfl
  unfold NormdG Normd at hz
  simp at hz

theorem mul_injective_normd {m n : ℕ} (hmn : Nat.Coprime m n) {u u' v v' : GaussianInt}
    (hu : u ∈ gaussS m) (hu' : u' ∈ gaussS m) (hv : v ∈ gaussS n) (hv' : v' ∈ gaussS n)
    (h : u * v = u' * v') : u = u' ∧ v = v' := by
  obtain ⟨Nu, Du⟩ := gaussS_spec hu
  obtain ⟨Nu', Du'⟩ := gaussS_spec hu'
  obtain ⟨Nv', -⟩ := gaussS_spec hv'
  have hcop : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v') := by
    rw [Nu, Nv']; exact Nat.isCoprime_iff_coprime.mpr hmn
  obtain ⟨w, hw⟩ := dvd_of_dvd_mul_coprime_norm ⟨v, h.symm⟩ hcop
  have hu0 : u ≠ 0 := gauss_ne_zero_of_normd Du
  have hn0 : Zsqrtd.norm u ≠ 0 := by
    intro h0
    exact hu0 ((Zsqrtd.norm_eq_zero_iff (by norm_num) u).mp h0)
  have hnw : Zsqrtd.norm w = 1 := by
    have := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_mul, Nu', ← Nu] at this
    apply mul_left_cancel₀ hn0
    rw [mul_one]; exact this.symm
  have hw1 : w = 1 := normdG_unit_eq_one Du (hw ▸ Du') hnw
  rw [hw1, mul_one] at hw
  refine ⟨hw.symm, ?_⟩
  rw [hw] at h
  exact mul_left_cancel₀ hu0 h

#print axioms mul_injective_normd

/- /solve#3 step 19 kbk r1: CONJUGATION preserves normalization (a+bi normalized ⇒ a-bi normalized, since
   b even ⇒ 2b ≡ 0 mod 4), so gaussS n is closed under star. -/
lemma normdG_star {z : GaussianInt} (hz : NormdG z) : NormdG (star z) := by
  unfold NormdG Normd at *
  simp only [Zsqrtd.re_star, Zsqrtd.im_star]
  omega

lemma star_mem_gaussS {n : ℕ} {z : GaussianInt} (hz : z ∈ gaussS n) : star z ∈ gaussS n := by
  rw [gaussS, Finset.mem_image] at hz ⊢
  obtain ⟨ab, hab, rfl⟩ := hz
  refine ⟨(ab.1, -ab.2), ?_, rfl⟩
  rw [mem_hcS] at hab ⊢
  obtain ⟨h1, h2⟩ := hab
  refine ⟨by simpa using h1, ?_⟩
  unfold Normd at h2 ⊢
  simp only
  omega

#print axioms star_mem_gaussS

/- /solve#3 step 20 (/thinkbigger): at a PRIME p, the normalized Gaussian integers of norm p are z and z̄ only
   (prime norm ⇒ prime element; unit cancellation). hc p = z + z̄ = 2 Re z follows. -/
lemma prime_of_norm_prime {z : GaussianInt} (hp : (Zsqrtd.norm z).natAbs.Prime) : Prime z := by
  rw [← irreducible_iff_prime]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff] at hu
    rw [hu] at hp; exact Nat.not_prime_one hp
  · rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul, Nat.prime_mul_iff] at hp
    rcases hp with ⟨-, h1⟩ | ⟨-, h1⟩
    · right; exact Zsqrtd.norm_eq_one_iff.mp h1
    · left; exact Zsqrtd.norm_eq_one_iff.mp h1

theorem gaussS_prime_unique {p : ℕ} (hp : p.Prime) {z z' : GaussianInt}
    (hz : z ∈ gaussS p) (hz' : z' ∈ gaussS p) : z' = z ∨ z' = star z := by
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  obtain ⟨Nz', Dz'⟩ := gaussS_spec hz'
  have hpz : Prime z := prime_of_norm_prime (by rw [Nz]; simpa using hp)
  have hdiv : z ∣ z' * star z' := by
    rw [← Zsqrtd.norm_eq_mul_conj, Nz', ← Nz, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right z (star z)
  have hn0 : Zsqrtd.norm z ≠ 0 := by rw [Nz]; exact_mod_cast hp.ne_zero
  rcases hpz.dvd_or_dvd hdiv with ⟨w, hw⟩ | ⟨w, hw⟩
  · left
    have hnw : Zsqrtd.norm w = 1 := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Nz', ← Nz] at this
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have := normdG_unit_eq_one Dz (hw ▸ Dz') hnw
    rw [hw, this, mul_one]
  · right
    have hnw : Zsqrtd.norm w = 1 := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, Nz', ← Nz] at this
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have := normdG_unit_eq_one Dz (hw ▸ normdG_star Dz') hnw
    rw [this, mul_one] at hw
    rw [← hw, star_star]

#print axioms gaussS_prime_unique

/- /solve#4 step 1 (/impossible): SPLIT-PRIME VALUE - at a prime p with a normalized z of norm p,
   gaussS p = {z, z̄} exactly (z ≠ z̄ since p is not a square) and hc p = 2 Re z. -/
theorem hc_prime_eq_two_re {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) :
    hc p = 2 * z.re := by
  have hsub : gaussS p = {z, star z} := by
    ext w
    constructor
    · intro hw
      rcases gaussS_prime_unique hp hz hw with h | h <;> simp [h]
    · intro hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hz
      · exact star_mem_gaussS hz
  have hne : z ≠ star z := by
    intro h
    have him : z.im = 0 := by
      have := congrArg Zsqrtd.im h
      rw [Zsqrtd.im_star] at this
      omega
    obtain ⟨Nz, -⟩ := gaussS_spec hz
    rw [Zsqrtd.norm_def, him] at Nz
    have hk : z.re.natAbs * z.re.natAbs = p := by
      have : z.re * z.re = (p : ℤ) := by linarith
      have h2 := congrArg Int.natAbs this
      rw [Int.natAbs_mul] at h2
      simpa using h2
    rw [← hk, Nat.prime_mul_iff] at hp
    rcases hp with ⟨hp1, h1⟩ | ⟨hp1, h1⟩ <;> (rw [h1] at hp1; exact Nat.not_prime_one hp1)
  rw [hc_eq_gauss, hsub, Finset.sum_pair hne, Zsqrtd.re_star]
  ring

#print axioms hc_prime_eq_two_re

/- /solve#4 step 2 (/thinkbigger): TWO-SQUARES UNIQUENESS on the Hecke side - any p = x² + y² with x odd,
   y even has x = ± Re z for the normalized z of norm p. (Feeds Jacobsthal: S(1)/2 is such an x.) -/
lemma toG_mem_gaussS {n : ℕ} {x y : ℤ} (h : x ^ 2 + y ^ 2 = (n : ℤ)) (hN : Normd x y) :
    toG (x, y) ∈ gaussS n :=
  Finset.mem_image_of_mem toG ((mem_hcS n (x, y)).mpr ⟨h, hN⟩)

theorem two_sq_odd_eq {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) {x y : ℤ}
    (h : x ^ 2 + y ^ 2 = (p : ℤ)) (hx : x % 2 = 1) (hy : y % 2 = 0) : x = z.re ∨ x = -z.re := by
  have hxy : (x + y) % 2 = 1 := by omega
  rcases exists_normalized_rotation x y hxy with hN | hN | hN | hN
  · left
    rcases gaussS_prime_unique hp hz (toG_mem_gaussS h hN) with e | e
    · have := congrArg Zsqrtd.re e; simpa [toG] using this
    · have := congrArg Zsqrtd.re e; simpa [toG, Zsqrtd.re_star] using this
  · exfalso; unfold Normd at hN; omega
  · right
    have h' : (-x) ^ 2 + (-y) ^ 2 = (p : ℤ) := by linarith [h]
    rcases gaussS_prime_unique hp hz (toG_mem_gaussS h' hN) with e | e
    · have := congrArg Zsqrtd.re e; simp [toG] at this; linarith
    · have := congrArg Zsqrtd.re e; simp [toG, Zsqrtd.re_star] at this; linarith
  · exfalso; unfold Normd at hN; omega

#print axioms two_sq_odd_eq
/-! sign of a_p(E32), arithmetic half: if p = a² + b² (a odd, b even, a + b ≡ 1 mod 4) and c = ±2a with
c ≡ p + 1 (mod 8)  [which is 8 ∣ #E = p + 1 - c], then c = 2a. So 8 ∣ #E(F_p) is exactly the missing sign. -/

lemma key8 : ∀ x y : ZMod 8, (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) → (y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6) →
    (x + y = 1 ∨ x + y = 5) → -2 * x - (x ^ 2 + y ^ 2 + 1) ≠ 0 := by decide

lemma zmod8_cases (a : ℤ) : (a : ZMod 8) = ((a % 8 : ℤ) : ZMod 8) := by
  have h := ZMod.intCast_mod a 8
  push_cast at h
  exact h.symm

theorem sign_from_mod8 (a b c : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 0) (hab : (a + b) % 4 = 1)
    (hc : c = 2 * a ∨ c = -2 * a) (h8 : (8 : ℤ) ∣ c - (a ^ 2 + b ^ 2 + 1)) : c = 2 * a := by
  rcases hc with h | h
  · exact h
  · exfalso
    subst h
    have hz : ((-2 * a - (a ^ 2 + b ^ 2 + 1) : ℤ) : ZMod 8) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8
    push_cast at hz
    have hx : (a : ZMod 8) = 1 ∨ (a : ZMod 8) = 3 ∨ (a : ZMod 8) = 5 ∨ (a : ZMod 8) = 7 := by
      rw [zmod8_cases a]
      have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have hy : (b : ZMod 8) = 0 ∨ (b : ZMod 8) = 2 ∨ (b : ZMod 8) = 4 ∨ (b : ZMod 8) = 6 := by
      rw [zmod8_cases b]
      have : b % 8 = 0 ∨ b % 8 = 2 ∨ b % 8 = 4 ∨ b % 8 = 6 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have hs : (a : ZMod 8) + (b : ZMod 8) = 1 ∨ (a : ZMod 8) + (b : ZMod 8) = 5 := by
      rw [← Int.cast_add, zmod8_cases (a + b)]
      have : (a + b) % 8 = 1 ∨ (a + b) % 8 = 5 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    exact key8 _ _ hx hy hs hz

/- /solve#4 step 3 (/jspace): SPLIT-PRIME VALUE FROM JACOBSTHAL - for p prime, any integers S1, Sr with
   S1² + Sr² = 4p, S1 even and 8 ∣ p + 1 + S1 force hc p = -S1. (Instantiated by s28 / s22 / t6+join5 / s20.) -/
lemma mod8_key : ∀ x y : ZMod 8, x ^ 2 + y ^ 2 + 1 + 2 * x = 0 →
    (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) ∧ (y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6) := by decide

theorem hc_split_from_jacobsthal {p : ℕ} (hp : p.Prime) {S1 Sr : ℤ}
    (h4 : S1 ^ 2 + Sr ^ 2 = 4 * p) (he : Even S1) (h8 : (8 : ℤ) ∣ (p : ℤ) + 1 + S1) :
    hc p = -S1 := by
  obtain ⟨x, hx⟩ := he
  have hS1 : S1 = 2 * x := by rw [hx]; ring
  have hSr : Even Sr := by
    have : Even (Sr ^ 2) := ⟨2 * p - 2 * x ^ 2, by rw [hS1] at h4; linarith⟩
    exact (Int.even_pow.mp this).1
  obtain ⟨y', hy'⟩ := hSr
  have hxy : x ^ 2 + y' ^ 2 = (p : ℤ) := by rw [hS1, hy'] at h4; nlinarith
  -- parities mod 8
  have h8' : ((x ^ 2 + y' ^ 2 + 1 + 2 * x : ℤ) : ZMod 8) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr
    rw [hxy, ← hS1]; exact h8
  push_cast at h8'
  obtain ⟨hxo, hye⟩ := mod8_key _ _ h8'
  have hxodd : x % 2 = 1 := by
    rw [zmod8_cases x] at hxo
    have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by
      have h := Int.emod_nonneg x (by norm_num : (8:ℤ) ≠ 0)
      have h' := Int.emod_lt_of_pos x (by norm_num : (0:ℤ) < 8)
      interval_cases hm : x % 8 <;> simp_all <;> revert hxo <;> decide
    omega
  have hyeven : y' % 2 = 0 := by
    rw [zmod8_cases y'] at hye
    have : y' % 8 = 0 ∨ y' % 8 = 2 ∨ y' % 8 = 4 ∨ y' % 8 = 6 := by
      have h := Int.emod_nonneg y' (by norm_num : (8:ℤ) ≠ 0)
      have h' := Int.emod_lt_of_pos y' (by norm_num : (0:ℤ) < 8)
      interval_cases hm : y' % 8 <;> simp_all <;> revert hye <;> decide
    omega
  -- a normalized z of norm p
  obtain ⟨z, hz⟩ : ∃ z, z ∈ gaussS p := by
    rcases exists_normalized_rotation x y' (by omega) with hN | hN | hN | hN
    · exact ⟨_, toG_mem_gaussS hxy hN⟩
    · exfalso; unfold Normd at hN; omega
    · exact ⟨_, toG_mem_gaussS (by linarith [hxy] : (-x) ^ 2 + (-y') ^ 2 = (p : ℤ)) hN⟩
    · exfalso; unfold Normd at hN; omega
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  have hpm := two_sq_odd_eq hp hz hxy hxodd hyeven
  have hre : z.re * z.re + z.im * z.im = (p : ℤ) := by
    have := Nz; rw [Zsqrtd.norm_def] at this; linarith
  unfold NormdG Normd at Dz
  have hsign := sign_from_mod8 z.re z.im (-S1) Dz.1 Dz.2.1 Dz.2.2
    (by rcases hpm with h | h <;> [right; left] <;> rw [hS1, h] <;> ring)
    (by
      have : -S1 - (z.re ^ 2 + z.im ^ 2 + 1) = -((p : ℤ) + 1 + S1) := by nlinarith [hre]
      rw [this]; exact (Int.dvd_neg).mpr h8)
  rw [hc_prime_eq_two_re hp hz, ← hsign]

#print axioms hc_split_from_jacobsthal
/-! /solve step 14 (/thinkbigger): for EVERY odd prime p, #{(x,y) ∈ F_p² : y² = x³ - x} = p + Σ_x χ(x³ - x)
(the Jacobsthal sum). So a_p(E32) = -Σ_x χ(x³-x) everywhere, and the whole Hecke match reduces to one classical
identity: Jacobsthal(p) = -2a for p = a² + b², a odd, a + b ≡ 1 mod 4. -/
open Finset

theorem card_affine_E32_jacobsthal (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ)
      = p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 - x) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 - x)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  simp [ZMod.card]; ring

/-- the Jacobsthal sum, computable, for the decide checks -/
def jac (p : ℕ) : ℤ :=
  ∑ x ∈ Finset.range p, (if (x ^ 3 + p * p - x) % p = 0 then 0
    else if ∃ y ∈ Finset.range p, (y * y) % p = (x ^ 3 + p * p - x) % p then 1 else -1)

def heckeC (p : ℕ) : ℤ :=
  ((Finset.Icc (-7 : ℤ) 7 ×ˢ Finset.Icc (-7 : ℤ) 7).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (p : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum
    (fun ab => ab.1)

/-- the classical identity, checked at the first p ≡ 1 mod 4: -Jacobsthal(p) = Hecke coefficient -/
theorem jacobsthal_eq_hecke_small :
    -jac 5 = heckeC 5 ∧ -jac 13 = heckeC 13 ∧ -jac 17 = heckeC 17 ∧ -jac 29 = heckeC 29 ∧
    -jac 37 = heckeC 37 ∧ -jac 41 = heckeC 41 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
/-! /solve step 16 (/thinkbigger): the Jacobsthal sum of y² = x³ - x is EVEN for every odd prime p
(so a_p(E32) = -S is even, as a_p = 2a requires). Mod 2 the sum counts x with x³ - x ≠ 0, i.e. p - 3. -/
open Finset

lemma roots_E32 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (univ.filter (fun x : ZMod p => x ^ 3 - x = 0)) = {0, 1, -1} := by
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  have : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
  rw [this, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  exact or_assoc

lemma card_roots_E32 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (univ.filter (fun x : ZMod p => x ^ 3 - x = 0)).card = 3 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h1 : (1 : ZMod p) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hch).symm
  rw [roots_E32 p hp2]
  refine Finset.card_eq_three.mpr ⟨0, 1, -1, zero_ne_one, ?_, h1, rfl⟩
  rw [Ne, eq_neg_iff_add_eq_zero, zero_add]; exact one_ne_zero

theorem jacobsthal_even (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Even (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)) := by
  have key : ∀ c : ZMod p, Even (quadraticChar (ZMod p) c - if c = 0 then 0 else 1) := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp
    · rcases quadraticChar_dichotomy hc with h | h <;> simp [h, hc]
  have hsplit : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)
      = ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 - x) - if x ^ 3 - x = 0 then 0 else 1)
        + ∑ x : ZMod p, (if x ^ 3 - x = 0 then (0 : ℤ) else 1) := by
    rw [← Finset.sum_add_distrib]; simp
  have hind : ∑ x : ZMod p, (if x ^ 3 - x = 0 then (0 : ℤ) else 1) = (p : ℤ) - 3 := by
    have hc : (univ.filter (fun x : ZMod p => ¬ (x ^ 3 - x = 0))).card = p - 3 := by
      have h : (univ.filter (fun x : ZMod p => x ^ 3 - x = 0)).card
          + (univ.filter (fun x : ZMod p => ¬ (x ^ 3 - x = 0))).card = (univ : Finset (ZMod p)).card := by
        exact Finset.card_filter_add_card_filter_not _
      rw [card_roots_E32 p hp2, card_univ, ZMod.card] at h
      omega
    have hp3 : 3 ≤ p := by
      have := (Fact.out : p.Prime).two_le; omega
    rw [show (∑ x : ZMod p, (if x ^ 3 - x = 0 then (0 : ℤ) else 1))
        = ((univ.filter (fun x : ZMod p => ¬ (x ^ 3 - x = 0))).card : ℤ) by
      rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl (fun x _ => ?_); split_ifs <;> simp_all]
    rw [hc]; push_cast [Nat.cast_sub hp3]; ring
  rw [hsplit, hind]
  refine (Finset.even_sum _ (fun x _ => key _)).add ?_
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  exact ⟨k - 1, by rw [hk]; push_cast; ring⟩
/-! /solve step 17 (/jspace): the twist law of the Jacobsthal sums S(t) = Σ_x χ(x³ - t x):
S(t·u²) = χ(u)·S(t) for every unit u. Corollary: for the congruent-number curves y² = x³ - n² x,
S(n²) = χ(n)·S(1), so every twist's a_p is ±a_p(E32). -/
open Finset

noncomputable def S (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℤ :=
  ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - t * x)

theorem S_twist (p : ℕ) [Fact p.Prime] (t u : ZMod p) (hu : u ≠ 0) :
    S p (t * u ^ 2) = quadraticChar (ZMod p) u * S p t := by
  unfold S
  have hre : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - t * u ^ 2 * x)
      = ∑ y : ZMod p, quadraticChar (ZMod p) ((u * y) ^ 3 - t * u ^ 2 * (u * y)) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ (fun y => rfl)).symm
  rw [hre, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have e : (u * y) ^ 3 - t * u ^ 2 * (u * y) = u ^ 2 * (u * (y ^ 3 - t * y)) := by ring
  rw [e, map_mul, map_mul, map_pow, quadraticChar_sq_one hu, one_mul]

theorem S_congruent_twist (p : ℕ) [Fact p.Prime] (n : ZMod p) (hn : n ≠ 0) :
    S p (n ^ 2) = quadraticChar (ZMod p) n * S p 1 := by
  have := S_twist p 1 n hn
  rwa [one_mul] at this
/-! /solve step 19 (/kbk rapid r1): the inner lemma of the Jacobsthal second moment:
Σ_t χ((a - t)(b - t)) = -1 for a ≠ b (any finite field of odd characteristic). -/
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- s ↦ 1 - c·s⁻¹ is a bijection of F (with Lean's 0⁻¹ = 0, 0 ↦ 1). -/
def shiftInvEquiv (c : F) (hc : c ≠ 0) : F ≃ F where
  toFun s := 1 - c * s⁻¹
  invFun v := c * (1 - v)⁻¹
  left_inv s := by
    by_cases hs : s = 0
    · simp [hs]
    · simp only [sub_sub_cancel, mul_inv, inv_inv]; field_simp
  right_inv v := by
    by_cases hv : v = 1
    · simp [hv]
    · have h1 : (1 - v) ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      simp only [mul_inv, inv_inv]; field_simp; ring

theorem sum_quadraticChar_mul_shift (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ s : F, quadraticChar F (s * (s - c)) = -1 := by
  have hterm : ∀ s : F, quadraticChar F (s * (s - c))
      = quadraticChar F (1 - c * s⁻¹) - if s = 0 then 1 else 0 := by
    intro s
    by_cases hs : s = 0
    · simp [hs]
    · have e : s * (s - c) = s ^ 2 * (1 - c * s⁻¹) := by field_simp
      rw [e, map_mul, map_pow, quadraticChar_sq_one hs, one_mul]; simp [hs]
  have hsum : ∑ x : F, quadraticChar F (1 - c * x⁻¹) = ∑ v : F, quadraticChar F v :=
    Fintype.sum_equiv (shiftInvEquiv c hc) _ _ (fun s => rfl)
  rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_sub_distrib, hsum,
    quadraticChar_sum_zero hF]
  simp

theorem sum_quadraticChar_two_roots (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ t : F, quadraticChar F ((a - t) * (b - t)) = -1 := by
  have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  rw [← sum_quadraticChar_mul_shift hF hc]
  exact (Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun s => by
    simp only [Equiv.coe_addLeft]; congr 1; ring)).symm

/-! /solve step 20 (/thinkbigger): Jacobsthal SECOND MOMENT for y² = x³ - t x over F_p:
Σ_t S(t)² = p (p - 1) (1 + χ(-1))  - i.e. 2p(p-1) for p ≡ 1 mod 4. With S_twist (s23) this is the two-square
identity (S(1)/2)² + (S(r)/2)² = p. -/

lemma inner_t_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x y : ZMod p) :
    ∑ t : ZMod p, quadraticChar (ZMod p) ((x ^ 2 - t) * (y ^ 2 - t))
      = if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  split_ifs with h
  · rw [h]
    have hterm : ∀ t : ZMod p, quadraticChar (ZMod p) ((y ^ 2 - t) * (y ^ 2 - t))
        = 1 - if t = y ^ 2 then 1 else 0 := by
      intro t
      by_cases ht : t = y ^ 2
      · simp [ht]
      · rw [← sq, quadraticChar_sq_one' (sub_ne_zero.mpr (Ne.symm ht))]; simp [ht]
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
    simp [ZMod.card]
  · exact sum_quadraticChar_two_roots hch h

lemma diag_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : ZMod p) :
    ∑ y : ZMod p, (if x ^ 2 = y ^ 2 then quadraticChar (ZMod p) x * quadraticChar (ZMod p) y else 0)
      = if x = 0 then 0 else 1 + quadraticChar (ZMod p) (-1) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  by_cases hx : x = 0
  · subst hx; simp
  · rw [if_neg hx, ← Finset.sum_filter]
    have hfil : (Finset.univ.filter (fun y : ZMod p => x ^ 2 = y ^ 2)) = {x, -x} := by
      ext y; simp [eq_comm (a := x ^ 2), sq_eq_sq_iff_eq_or_eq_neg]
    have hne : x ≠ -x := by
      intro h; apply hx
      have : (2 : ZMod p) * x = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h2 | h2
      · exact absurd h2 (Ring.two_ne_zero hch)
      · exact h2
    rw [hfil, Finset.sum_pair hne, ← map_mul, ← map_mul, show x * x = x ^ 2 by ring,
      show x * -x = (-1) * x ^ 2 by ring, map_mul, quadraticChar_sq_one' hx, mul_one]

theorem jacobsthal_second_moment (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - t * x)) ^ 2
      = (p : ℤ) * (p - 1) * (1 + quadraticChar (ZMod p) (-1)) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set χ := quadraticChar (ZMod p) with hχ
  have step1 : ∀ t : ZMod p, (∑ x : ZMod p, χ (x ^ 3 - t * x)) ^ 2
      = ∑ x : ZMod p, ∑ y : ZMod p, χ x * χ y * χ ((x ^ 2 - t) * (y ^ 2 - t)) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1; ring
  rw [Finset.sum_congr rfl (fun t _ => step1 t), Finset.sum_comm]
  have step2 : ∀ x : ZMod p, ∑ t : ZMod p, ∑ y : ZMod p, χ x * χ y * χ ((x ^ 2 - t) * (y ^ 2 - t))
      = ∑ y : ZMod p, χ x * χ y * (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum, inner_t_sum p hp2 x y]
  rw [Finset.sum_congr rfl (fun x _ => step2 x)]
  have step3 : ∀ x : ZMod p, ∑ y : ZMod p, χ x * χ y * (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1)
      = (p : ℤ) * (∑ y : ZMod p, (if x ^ 2 = y ^ 2 then χ x * χ y else 0)) - χ x * ∑ y : ZMod p, χ y := by
    intro x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun x _ => step3 x), Finset.sum_sub_distrib, ← Finset.mul_sum,
    quadraticChar_sum_zero hch]
  simp only [mul_zero, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_congr rfl (fun x _ => diag_sum p hp2 x)]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    rw [Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [hc]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  push_cast [Nat.cast_sub hp1]
  ring

/-! /solve step 21 (/winner): JACOBSTHAL'S TWO-SQUARE IDENTITY for y² = x³ - x, every prime p ≡ 1 mod 4:
S(1)² + S(r)² = 4p for any non-residue r  (so (S(1)/2)² + (S(r)/2)² = p and |a_p(E32)| = |S(1)| = 2|a|). -/

lemma sum_sq_fiber (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (f : ZMod p → ℤ) :
    ∑ u : ZMod p, f (u ^ 2) = ∑ t : ZMod p, (quadraticChar (ZMod p) t + 1) * f t := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := fun u : ZMod p => u ^ 2)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]), Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  have h := quadraticChar_card_sqrts hch t
  rw [← h]; congr 2; ext y; simp

lemma S_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : S p 0 = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold S
  have : ∀ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 0 * x) = quadraticChar (ZMod p) x := by
    intro x
    rw [zero_mul, sub_zero, map_pow]
    by_cases hx : x = 0
    · simp [hx]
    · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl (fun x _ => this x), quadraticChar_sum_zero hch]

theorem jacobsthal_two_squares (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hp4 : quadraticChar (ZMod p) (-1) = 1) {r : ZMod p} (hr : quadraticChar (ZMod p) r = -1) :
    S p 1 ^ 2 + S p r ^ 2 = 4 * p := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hr0 : r ≠ 0 := by intro h; rw [h, quadraticChar_zero] at hr; norm_num at hr
  set χ := quadraticChar (ZMod p)
  -- the second moment in S-notation
  have hM : ∑ t : ZMod p, S p t ^ 2 = 2 * p * (p - 1) := by
    have := jacobsthal_second_moment p hp2
    rw [hp4] at this; unfold S; rw [this]; ring
  -- squares: Σ_u S(u²)² = (p-1) S(1)²
  have hA : ∑ u : ZMod p, S p (u ^ 2) ^ 2 = (p - 1) * S p 1 ^ 2 := by
    have : ∀ u : ZMod p, S p (u ^ 2) ^ 2 = (1 - if u = 0 then 1 else 0) * S p 1 ^ 2 := by
      intro u
      by_cases hu : u = 0
      · simp [hu, S_zero p hp2]
      · have h := S_twist p 1 u hu
        rw [one_mul] at h
        rw [h, mul_pow, quadraticChar_sq_one hu]; simp [hu]
    rw [Finset.sum_congr rfl (fun u _ => this u), ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp [ZMod.card]
  -- non-squares: Σ_u S(r u²)² = (p-1) S(r)²
  have hB : ∑ u : ZMod p, S p (r * u ^ 2) ^ 2 = (p - 1) * S p r ^ 2 := by
    have : ∀ u : ZMod p, S p (r * u ^ 2) ^ 2 = (1 - if u = 0 then 1 else 0) * S p r ^ 2 := by
      intro u
      by_cases hu : u = 0
      · simp [hu, S_zero p hp2]
      · rw [S_twist p r u hu, mul_pow, quadraticChar_sq_one hu]; simp [hu]
    rw [Finset.sum_congr rfl (fun u _ => this u), ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp [ZMod.card]
  -- fibres: Σ_u f(u²) = Σ (χt+1) f t ; Σ_u f(r u²) = Σ (1-χt) f t
  have hA' := sum_sq_fiber p hp2 (fun t => S p t ^ 2)
  have hB' : ∑ u : ZMod p, S p (r * u ^ 2) ^ 2 = ∑ t : ZMod p, (1 - χ t) * S p t ^ 2 := by
    rw [sum_sq_fiber p hp2 (fun t => S p (r * t) ^ 2)]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ r hr0) _ (fun y => (1 - χ y) * S p y ^ 2) (fun t => ?_)
    change _ = (1 - χ (r * t)) * S p (r * t) ^ 2
    have : χ (r * t) = - χ t := by rw [map_mul, hr]; ring
    rw [this]; ring
  have key : (p - 1 : ℤ) * (S p 1 ^ 2 + S p r ^ 2) = (p - 1) * (4 * p) := by
    have e1 := hA.symm.trans hA'
    have e2 := hB.symm.trans hB'
    have : (p - 1 : ℤ) * S p 1 ^ 2 + (p - 1) * S p r ^ 2 = 2 * ∑ t : ZMod p, S p t ^ 2 := by
      rw [e1, e2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_); ring
    rw [hM] at this; linarith
  have hp1 : (p - 1 : ℤ) ≠ 0 := by
    have := (Fact.out : p.Prime).two_le; omega
  exact mul_left_cancel₀ hp1 key
/-! /solve#2 step 3 (/jspace): 2Q = (0,0) for Q = (i, 1 - i) on y² = x³ - x (i² = -1), in Mathlib's point group. -/
open WeierstrassCurve WeierstrassCurve.Affine

def E32 (F : Type*) [Field F] : WeierstrassCurve.Affine F := ⟨0, 0, 0, -1, 0⟩

variable {F : Type*} [Field F] [DecidableEq F]

lemma one_sub_i_ne (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) : (1 - i) ≠ 0 := by
  intro h'; have : i = 1 := by linear_combination -h'
  rw [this] at hi; exact h2 (by linear_combination hi)

theorem E32_nonsingular_i (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    (E32 F).Nonsingular i (1 - i) := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp only [E32]; linear_combination (1 - i) * hi, Or.inr ?_⟩
  simp only [E32]
  intro h
  apply one_sub_i_ne h2 hi
  have : (2 : F) * (1 - i) = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left h2

theorem E32_nonsingular_zero (h2 : (2 : F) ≠ 0) : (E32 F).Nonsingular 0 0 := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp [E32], Or.inl ?_⟩
  simp [E32]

/-- the doubling slope at Q -/
lemma slope_Q (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    (E32 F).slope i i (1 - i) (1 - i) = -2 / (1 - i) := by
  have hn : (1 - i) ≠ (E32 F).negY i (1 - i) := by
    simp only [negY, E32]
    intro h; apply one_sub_i_ne h2 hi
    have : (2 : F) * (1 - i) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left h2
  rw [slope_of_Y_ne rfl hn]
  have hd : (1 - i) - (E32 F).negY i (1 - i) = 2 * (1 - i) := by simp only [negY, E32]; ring
  rw [hd]
  simp only [E32]
  have hne := one_sub_i_ne h2 hi
  field_simp
  linear_combination (3 : F) * hi

theorem two_Q (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    (Point.some i (1 - i) (E32_nonsingular_i h2 hi) + Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point)
      = Point.some 0 0 (E32_nonsingular_zero h2) := by
  have hxy : ¬(i = i ∧ (1 - i) = (E32 F).negY i (1 - i)) := by
    rintro ⟨-, h⟩
    simp only [negY, E32] at h
    apply one_sub_i_ne h2 hi
    have : (2 : F) * (1 - i) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left h2
  rw [Point.add_some hxy]
  have hne := one_sub_i_ne h2 hi
  have hX : (E32 F).addX i i ((E32 F).slope i i (1 - i) (1 - i)) = 0 := by
    rw [slope_Q h2 hi]; simp only [addX, E32]; field_simp; linear_combination (4 - 2 * i) * hi
  have hY : (E32 F).addY i i (1 - i) ((E32 F).slope i i (1 - i) (1 - i)) = 0 := by
    rw [addY, negAddY, hX, slope_Q h2 hi]; simp only [negY, E32]; field_simp
    linear_combination (-1 : F) * hi
  simp only [hX, hY]

theorem E32_nonsingular_root (h2 : (2 : F) ≠ 0) {e : F} (he : e ^ 3 - e = 0) (hd : 3 * e ^ 2 - 1 ≠ 0) :
    (E32 F).Nonsingular e 0 := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp only [E32]; linear_combination -he, Or.inl ?_⟩
  simp only [E32]; intro h; apply hd; linear_combination -h

theorem E32_root_self_neg (h2 : (2 : F) ≠ 0) {e : F} (he : e ^ 3 - e = 0) (hd : 3 * e ^ 2 - 1 ≠ 0) :
    -(Point.some e 0 (E32_nonsingular_root h2 he hd) : (E32 F).Point) = Point.some e 0 (E32_nonsingular_root h2 he hd) := by
  rw [Point.neg_some]
  congr 1
  simp [negY, E32]

theorem E32_root_two_torsion (h2 : (2 : F) ≠ 0) {e : F} (he : e ^ 3 - e = 0) (hd : 3 * e ^ 2 - 1 ≠ 0) :
    (2 : ℕ) • (Point.some e 0 (E32_nonsingular_root h2 he hd) : (E32 F).Point) = 0 := by
  rw [two_nsmul]
  nth_rewrite 1 [← E32_root_self_neg h2 he hd]
  exact neg_add_cancel _

/-! /solve#2 step 5 (/jspace): 8 ∣ Nat.card of Mathlib's point group of y² = x³ - x over any field with 2 ≠ 0 that
contains i with i² = -1. S = ⟨Q⟩ has order 4; T₁ = (1,0) ∉ S has order 2 in E/S. -/

section eight
variable (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1)

lemma e0 : (0 : F) ^ 3 - 0 = 0 := by ring
lemma e1 : (1 : F) ^ 3 - 1 = 0 := by ring
lemma d0 : 3 * (0 : F) ^ 2 - 1 ≠ 0 := by norm_num
lemma d1 (h2 : (2 : F) ≠ 0) : 3 * (1 : F) ^ 2 - 1 ≠ 0 := by
  intro h; apply h2; linear_combination h

/-- Q has additive order 4. -/
theorem addOrderOf_Q :
    addOrderOf (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) = 4 := by
  have hT0 : (Point.some 0 0 (E32_nonsingular_zero h2) : (E32 F).Point)
      = Point.some 0 0 (E32_nonsingular_root h2 e0 d0) := rfl
  have h2Q : (2 : ℕ) • (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point)
      = Point.some 0 0 (E32_nonsingular_zero h2) := by
    rw [two_nsmul, two_Q h2 hi]
  have h4Q : (2 ^ (1 + 1) : ℕ) • (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) = 0 := by
    rw [show (2 ^ (1 + 1) : ℕ) = 2 * 2 by norm_num, mul_nsmul, h2Q, hT0, E32_root_two_torsion h2 e0 d0]
  have hn : ¬ (2 ^ 1 : ℕ) • (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) = 0 := by
    rw [pow_one, h2Q]; exact Point.some_ne_zero _
  have := addOrderOf_eq_prime_pow (p := 2) hn h4Q
  simpa using this

/-- T₁ = (1, 0) is not a multiple of Q. -/
theorem T1_not_mem :
    (Point.some 1 0 (E32_nonsingular_root h2 e1 (d1 h2)) : (E32 F).Point) ∉
      AddSubgroup.zmultiples (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) := by
  set Q : (E32 F).Point := Point.some i (1 - i) (E32_nonsingular_i h2 hi)
  intro hm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  have hord : addOrderOf Q = 4 := addOrderOf_Q h2 hi
  have hk4 : k • Q = (k % 4) • Q := by
    have := mod_addOrderOf_zsmul Q k; rw [hord] at this; exact this.symm
  have hi1 : i ≠ 1 := by
    intro h; rw [h] at hi; apply h2; linear_combination hi
  rw [hk4] at hk
  have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> rw [h] at hk
  · simp at hk
  · simp only [one_zsmul, Q] at hk
    exact hi1 (Point.some.inj hk).1
  · have : (2 : ℤ) • Q = Point.some 0 0 (E32_nonsingular_zero h2) := by
      rw [show (2 : ℤ) • Q = (2 : ℕ) • Q by norm_cast, two_nsmul, two_Q h2 hi]
    rw [this] at hk
    exact zero_ne_one (Point.some.inj hk).1
  · have : (3 : ℤ) • Q = -Q := by
      have h4 : (4 : ℤ) • Q = 0 := by
        have := addOrderOf_nsmul_eq_zero Q; rw [hord] at this; exact_mod_cast this
      have : (3 : ℤ) • Q = (4 : ℤ) • Q - Q := by rw [sub_eq_add_neg, ← neg_one_zsmul, ← add_zsmul]; norm_num
      rw [this, h4, zero_sub]
    rw [this, Point.neg_some] at hk
    exact hi1 (Point.some.inj hk).1

/-- 8 divides the size of the point group. -/
theorem eight_dvd_card_points (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    8 ∣ Nat.card (E32 F).Point := by
  set Q : (E32 F).Point := Point.some i (1 - i) (E32_nonsingular_i h2 hi)
  set S := AddSubgroup.zmultiples Q
  set T : (E32 F).Point := Point.some 1 0 (E32_nonsingular_root h2 e1 (d1 h2))
  have hS : Nat.card S = 4 := by rw [Nat.card_zmultiples, addOrderOf_Q h2 hi]
  have hTq : addOrderOf (QuotientAddGroup.mk T : (E32 F).Point ⧸ S) = 2 := by
    apply addOrderOf_eq_prime
    · rw [two_nsmul, ← QuotientAddGroup.mk_add, ← two_nsmul, E32_root_two_torsion h2 e1 (d1 h2)]; rfl
    · intro h
      exact T1_not_mem h2 hi ((QuotientAddGroup.eq_zero_iff T).mp h)
  have hdq : 2 ∣ Nat.card ((E32 F).Point ⧸ S) := hTq ▸ addOrderOf_dvd_natCard _
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S, hS]
  obtain ⟨m, hm⟩ := hdq
  exact ⟨m, by rw [hm]; ring⟩
end eight

/-! /solve#2 step 6 (/thinkbigger): 8 ∣ #E32(F_p) for EVERY prime p ≡ 1 mod 4, on Mathlib's point type over ZMod p. -/
#check @ZMod.exists_sq_eq_neg_one_iff

theorem eight_dvd_card_points_zmod (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    8 ∣ Nat.card (E32 (ZMod p)).Point := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨i, hi⟩ := hsq
  exact eight_dvd_card_points h2 (i := i) (by rw [hi]; ring)

/- /solve#4 step 4 (/thinkbigger): THE SPLIT-PRIME COEFFICIENT, unconditional. For every prime p ≡ 1 mod 4:
   hc p = p - #{(x,y) ∈ F_p² : y² = x³ - x}  (= the official a_p). -/
theorem card_point_eq_card_equation_add_one' {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    Nat.card W.Point = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := by
  rw [Nat.card_congr W.nonsingularPointEquiv]
  have : {xy : F × F // W.Nonsingular xy.1 xy.2} ≃ {xy : F × F // W.Equation xy.1 xy.2} :=
    Equiv.subtypeEquivRight (fun xy => (W.equation_iff_nonsingular).symm)
  change Nat.card (Option {xy : F × F // W.Nonsingular xy.1 xy.2}) = _
  classical
  rw [Nat.card_congr this.optionCongr, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]

theorem hc_split_prime (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    hc p = (p : ℤ) - ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set S1 : ℤ := ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) with hS1
  have haff := card_affine_E32_jacobsthal p hp2
  rw [← hS1] at haff
  -- (1) two squares
  have hm1 : quadraticChar (ZMod p) (-1) = 1 := by
    have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq
  obtain ⟨r, hr⟩ := quadraticChar_exists_neg_one hch
  have h4 := jacobsthal_two_squares p hp2 hm1 hr
  have hS1eq : S p 1 = S1 := by simp [S, hS1]
  rw [hS1eq] at h4
  -- (2) even
  have he : Even S1 := jacobsthal_even p hp2
  -- (3) 8 | p + 1 + S1 via the point count
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hch
  haveI : (E32 (ZMod p)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : (E32 (ZMod p)).Δ = 64 := by
      simp [E32, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]; ring
    rw [hΔ, isUnit_iff_ne_zero, show (64 : ZMod p) = 2 ^ 6 by norm_num]
    exact pow_ne_zero _ h2
  have h8n := eight_dvd_card_points_zmod p hp4
  rw [card_point_eq_card_equation_add_one'] at h8n
  have hcount : Nat.card {xy : ZMod p × ZMod p // (E32 (ZMod p)).Equation xy.1 xy.2}
      = (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card := by
    have hiff : ∀ xy : ZMod p × ZMod p, (E32 (ZMod p)).Equation xy.1 xy.2 ↔ xy.2 ^ 2 = xy.1 ^ 3 - xy.1 := by
      intro xy
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [E32]; constructor <;> intro h <;> linear_combination h
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcount] at h8n
  have h8 : (8 : ℤ) ∣ (p : ℤ) + 1 + S1 := by
    have := Int.natCast_dvd_natCast.mpr h8n
    push_cast at this
    rw [haff] at this
    convert this using 1; ring
  rw [hc_split_from_jacobsthal hp.out h4 he h8, haff]
  ring

#print axioms hc_split_prime
