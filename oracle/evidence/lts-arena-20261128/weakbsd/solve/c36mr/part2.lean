
/-! ===== c36 multiplicativity + Hecke recursion, ported from the E32 Gaussian template to ℤ√-3 ===== -/

theorem c36_one : c36 1 = 1 := by decide

theorem c36_two_dvd {n : ℕ} (hn : 2 ∣ n) : c36 n = 0 := by
  unfold c36
  apply Finset.sum_eq_zero
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨_, h1, _, h3⟩ := hab
  exfalso
  obtain ⟨k1, e1⟩ := Int.even_mul_pred_self ab.1
  obtain ⟨k2, e2⟩ := Int.even_mul_pred_self ab.2
  obtain ⟨m, rfl⟩ := hn
  push_cast at h1
  have : ab.1 + ab.2 = 2 * (m : ℤ) - 2 * ab.2 - 2 * k1 - 6 * k2 := by
    linear_combination h1 - e1 - 3 * e2
  omega

theorem c36_three_dvd {n : ℕ} (hn : 3 ∣ n) : c36 n = 0 := by
  unfold c36
  apply Finset.sum_eq_zero
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨_, h1, h2, _⟩ := hab
  exfalso
  have e : (ab.1 ^ 2 + 3 * ab.2 ^ 2) % 3 = 1 := by
    simp [pow_two, Int.add_emod, Int.mul_emod, h2]
  obtain ⟨m, rfl⟩ := hn
  push_cast at h1
  rw [h1] at e
  omega

def N3 (x y : ℤ) : Prop := x % 3 = 1 ∧ (x + y) % 2 = 1

instance (x y : ℤ) : Decidable (N3 x y) := by unfold N3; infer_instance

lemma mod3_iff (x : ℤ) : x % 3 = 1 ↔ (x : ZMod 3) = 1 := by
  have h := ZMod.intCast_eq_intCast_iff' x 1 3
  push_cast at h
  constructor
  · intro h'; exact h.mpr (by omega)
  · intro h'; have := h.mp h'; omega

lemma mod2_iff (x : ℤ) : x % 2 = 1 ↔ (x : ZMod 2) = 1 := by
  have h := ZMod.intCast_eq_intCast_iff' x 1 2
  push_cast at h
  constructor
  · intro h'; exact h.mpr (by omega)
  · intro h'; have := h.mp h'; omega

lemma n3_iff' (x y : ℤ) : N3 x y ↔ (x : ZMod 3) = 1 ∧ (x : ZMod 2) + (y : ZMod 2) = 1 := by
  unfold N3; rw [mod3_iff, mod2_iff, Int.cast_add]

theorem n3_mul {a b c d : ℤ} (h1 : N3 a b) (h2 : N3 c d) :
    N3 (a * c + -3 * b * d) (a * d + b * c) := by
  rw [n3_iff'] at *
  obtain ⟨ha, hab⟩ := h1
  obtain ⟨hc, hcd⟩ := h2
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h2' : (2 : ZMod 2) = 0 := by decide
  push_cast
  constructor
  · linear_combination (c : ZMod 3) * ha + hc + (-(b : ZMod 3) * d) * h3
  · linear_combination ((c : ZMod 2) + d) * hab + hcd + (-2 * (b : ZMod 2) * d) * h2'

theorem n3_div {a b c d : ℤ} (h1 : N3 a b) (h : N3 (a * c + -3 * b * d) (a * d + b * c)) :
    N3 c d := by
  rw [n3_iff'] at *
  obtain ⟨ha, hab⟩ := h1
  obtain ⟨hx, hxy⟩ := h
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h2' : (2 : ZMod 2) = 0 := by decide
  push_cast at hx hxy
  constructor
  · linear_combination hx - (c : ZMod 3) * ha + ((b : ZMod 3) * d) * h3
  · linear_combination hxy - ((c : ZMod 2) + d) * hab + (2 * (b : ZMod 2) * d) * h2'

lemma n3_neg_mul {P a b : ℤ} (hP3 : P % 3 = 2) (hP2 : P % 2 = 1) :
    N3 (P * a) (P * b) ↔ N3 (-a) (-b) := by
  rw [n3_iff', n3_iff']
  have e3 : (P : ZMod 3) = -1 := by
    have h := ZMod.intCast_eq_intCast_iff' P (-1) 3
    push_cast at h
    exact h.mpr (by omega)
  have e2 : (P : ZMod 2) = 1 := by
    have h := ZMod.intCast_eq_intCast_iff' P 1 2
    push_cast at h
    exact h.mpr (by omega)
  push_cast
  rw [e3, e2, ZMod.neg_eq_self_mod_two (a : ZMod 2), ZMod.neg_eq_self_mod_two (b : ZMod 2)]
  simp

/-! the norm-form set -/
def cS (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)

lemma c36_def (n : ℕ) : c36 n = (cS n).sum (fun ab => ab.1) := rfl

lemma bound3 {a b n : ℤ} (h : a ^ 2 + 3 * b ^ 2 = n) : (-n ≤ a ∧ a ≤ n) ∧ (-n ≤ b ∧ b ≤ n) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - 1),
    sq_nonneg (a + 1), sq_nonneg (b - 1), sq_nonneg (b + 1)]

lemma mem_cS (n : ℕ) (ab : ℤ × ℤ) :
    ab ∈ cS n ↔ ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ N3 ab.1 ab.2 := by
  unfold cS N3
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h, hn⟩; exact ⟨bound3 h, h, hn⟩

/-! inert primes p ≡ 2 mod 3, p odd -/
theorem inert3_dvd {p : ℕ} [hp : Fact p.Prime] (h3 : p % 3 = 2) (hp2 : p ≠ 2) {a b : ℤ}
    (h : (p : ℤ) ∣ a ^ 2 + 3 * b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have hz : (a : ZMod p) ^ 2 + 3 * (b : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + 3 * b ^ 2) p).mpr h
    push_cast at this; exact this
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : ((p : ℕ) : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by exact_mod_cast h0)
    have hd' : p ∣ 2 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by norm_num) hd'
    have := hp.out.two_le
    omega
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    set t := (a : ZMod p) / b with htdef
    have hta : t * b = a := div_mul_cancel₀ _ hb
    have ht : (t ^ 2 + 3) * (b : ZMod p) ^ 2 = 0 := by
      rw [← hz, ← hta]; ring
    have ht' : t ^ 2 + 3 = 0 := by
      rcases mul_eq_zero.mp ht with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h') hb
    set ω := (t - 1) * (2 : ZMod p)⁻¹ with hωdef
    have hω2 : 2 * ω = t - 1 := by
      rw [show 2 * ω = (t - 1) * (2 * 2⁻¹) by simp only [hωdef]; ring, mul_inv_cancel₀ h2, mul_one]
    have hq4 : 4 * (ω ^ 2 + ω + 1) = 0 := by
      have e : 4 * (ω ^ 2 + ω + 1) = (2 * ω) ^ 2 + 2 * (2 * ω) + 4 := by ring
      rw [e, hω2]; linear_combination ht'
    have hq : ω ^ 2 + ω + 1 = 0 := by
      have h4 : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      rcases mul_eq_zero.mp hq4 with h' | h'
      · exact absurd h' h4
      · exact h'
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hq
    have hω1 : ω = 1 := by rw [← cbrt_inert p h3 ω, hω3, one_pow]
    rw [hω1] at hq
    have h3z : ((3 : ℤ) : ZMod p) = 0 := by push_cast; linear_combination hq
    have hd : ((p : ℕ) : ℤ) ∣ 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp h3z
    have hd' : p ∣ 3 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by norm_num) hd'
    omega
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz; simpa using hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

lemma inert3_split {p : ℕ} [hp : Fact p.Prime] (h3 : p % 3 = 2) (hp2 : p ≠ 2) (k : ℕ) {a b : ℤ}
    (h : a ^ 2 + 3 * b ^ 2 = (p : ℤ) ^ (k + 2)) :
    ∃ a' b', a = p * a' ∧ b = p * b' ∧ a' ^ 2 + 3 * b' ^ 2 = (p : ℤ) ^ k := by
  have hd : (p : ℤ) ∣ a ^ 2 + 3 * b ^ 2 := by rw [h]; exact dvd_pow_self _ (by omega)
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := inert3_dvd h3 hp2 hd
  refine ⟨a', b', rfl, rfl, ?_⟩
  have hp2' : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  apply mul_left_cancel₀ hp2'
  rw [pow_add] at h
  linear_combination h

theorem c36_inert_step {p : ℕ} [hp : Fact p.Prime] (h3 : p % 3 = 2) (hp2 : p ≠ 2) (k : ℕ) :
    c36 (p ^ (k + 2)) = -(p : ℤ) * c36 (p ^ k) := by
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hP3 : (p : ℤ) % 3 = 2 := by omega
  have hP2 : (p : ℤ) % 2 = 1 := by omega
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [c36_def, c36_def, Finset.mul_sum]
  apply Finset.sum_nbij' (fun ab : ℤ × ℤ => (-(ab.1 / (p:ℤ)), -(ab.2 / (p:ℤ))))
    (fun ab : ℤ × ℤ => (-(p:ℤ) * ab.1, -(p:ℤ) * ab.2))
  · rintro ⟨a, b⟩ hab
    rw [mem_cS] at hab
    rw [mem_cS]
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert3_split h3 hp2 k h
    dsimp only at hn ⊢
    rw [Int.mul_ediv_cancel_left _ hp0, Int.mul_ediv_cancel_left _ hp0]
    push_cast
    exact ⟨by linear_combination h', (n3_neg_mul hP3 hP2).mp hn⟩
  · rintro ⟨a, b⟩ hab
    rw [mem_cS] at hab
    rw [mem_cS]
    obtain ⟨h, hn⟩ := hab
    push_cast at h ⊢
    dsimp only at hn ⊢
    refine ⟨by linear_combination (p:ℤ) ^ 2 * h, ?_⟩
    have e1 : -(p:ℤ) * a = p * (-a) := by ring
    have e2 : -(p:ℤ) * b = p * (-b) := by ring
    rw [e1, e2, n3_neg_mul hP3 hP2, neg_neg, neg_neg]
    exact hn
  · rintro ⟨a, b⟩ hab
    rw [mem_cS] at hab
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert3_split h3 hp2 k h
    simp only [Int.mul_ediv_cancel_left _ hp0, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨a, b⟩ hab
    have e1 : -(p:ℤ) * a = p * (-a) := by ring
    have e2 : -(p:ℤ) * b = p * (-b) := by ring
    simp only [e1, e2, Int.mul_ediv_cancel_left _ hp0, neg_neg]
  · rintro ⟨a, b⟩ hab
    rw [mem_cS] at hab
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert3_split h3 hp2 k h
    simp only [Int.mul_ediv_cancel_left _ hp0]
    ring

/-! ℤ√-3 -/
abbrev ZE := ℤ√(-3)

instance : NoZeroDivisors ZE where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have h1 := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul] at h1
    have h0 : Zsqrtd.norm (0 : ZE) = 0 := by simp [Zsqrtd.norm_def]
    rw [h0] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by norm_num) a).mp h2)
    · exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by norm_num) b).mp h2)

instance : IsDomain ZE := NoZeroDivisors.to_isDomain _

def NE (z : ZE) : Prop := N3 z.re z.im

lemma normE (z : ZE) : Zsqrtd.norm z = z.re ^ 2 + 3 * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

theorem ne_mul {z w : ZE} (hz : NE z) (hw : NE w) : NE (z * w) := by
  unfold NE at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  exact n3_mul hz hw

theorem ne_div {z w : ZE} (hz : NE z) (hzw : NE (z * w)) : NE w := by
  unfold NE at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at hzw
  exact n3_div hz hzw

theorem ne_one : NE 1 := by unfold NE N3; decide

lemma ne_star {z : ZE} (hz : NE z) : NE (star z) := by
  unfold NE N3 at *
  simp only [Zsqrtd.re_star, Zsqrtd.im_star]
  omega

def toE (ab : ℤ × ℤ) : ZE := ⟨ab.1, ab.2⟩

lemma toE_injective : Function.Injective toE := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [toE, Zsqrtd.mk.injEq] at h
  rw [h.1, h.2]

def eS (n : ℕ) : Finset ZE := (cS n).image toE

theorem c36_eq_E (n : ℕ) : c36 n = (eS n).sum (fun z => z.re) := by
  rw [c36_def, eS, Finset.sum_image (fun x _ y _ h => toE_injective h)]
  rfl

theorem eS_spec {n : ℕ} {z : ZE} (hz : z ∈ eS n) : Zsqrtd.norm z = n ∧ NE z := by
  rw [eS, Finset.mem_image] at hz
  obtain ⟨ab, hab, rfl⟩ := hz
  rw [mem_cS] at hab
  refine ⟨?_, hab.2⟩
  rw [normE]
  simp only [toE]
  linear_combination hab.1

lemma ne_unit_eq_one {u w : ZE} (hu : NE u) (huw : NE (u * w)) (hw : Zsqrtd.norm w = 1) : w = 1 := by
  obtain ⟨x, y⟩ := w
  obtain ⟨a, b⟩ := u
  rw [normE] at hw
  simp only at hw
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  unfold NE at hu huw
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at huw
  simp only at hu huw
  unfold N3 at hu huw
  interval_cases x <;> interval_cases y <;> first
    | rfl
    | (exfalso; omega)
    | (exfalso; norm_num at hw; done)
    | (exfalso; ring_nf at huw; omega)
    | (exfalso; simp only [mul_neg, mul_one, mul_zero, neg_mul, one_mul, zero_mul, add_zero, zero_add, sub_zero, neg_zero, neg_neg] at huw; omega)

theorem isCoprime_of_norm_coprimeE {u v : ZE}
    (h : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v)) : IsCoprime u v := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨(a : ZE) * star u, (b : ZE) * star v, ?_⟩
  have h1 := Zsqrtd.norm_eq_mul_conj u
  have h2 := Zsqrtd.norm_eq_mul_conj v
  have h3 : ((a * Zsqrtd.norm u + b * Zsqrtd.norm v : ℤ) : ZE) = 1 := by rw [hab]; simp
  push_cast at h3
  rw [h1, h2] at h3
  linear_combination h3

lemma ne_ne_zero {z : ZE} (hz : NE z) : z ≠ 0 := by
  rintro rfl
  unfold NE N3 at hz
  simp at hz

theorem mul_injective_ne {m n : ℕ} (hmn : Nat.Coprime m n) {u u' v v' : ZE}
    (hu : u ∈ eS m) (hu' : u' ∈ eS m) (hv : v ∈ eS n) (hv' : v' ∈ eS n)
    (h : u * v = u' * v') : u = u' ∧ v = v' := by
  obtain ⟨Nu, Du⟩ := eS_spec hu
  obtain ⟨Nu', Du'⟩ := eS_spec hu'
  obtain ⟨Nv', -⟩ := eS_spec hv'
  have hcop : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v') := by
    rw [Nu, Nv']; exact Nat.isCoprime_iff_coprime.mpr hmn
  obtain ⟨w, hw⟩ := (isCoprime_of_norm_coprimeE hcop).dvd_of_dvd_mul_right ⟨v, h.symm⟩
  have hu0 : u ≠ 0 := ne_ne_zero Du
  have hn0 : Zsqrtd.norm u ≠ 0 := by
    intro h0
    exact hu0 ((Zsqrtd.norm_eq_zero_iff (by norm_num) u).mp h0)
  have hnw : Zsqrtd.norm w = 1 := by
    have := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_mul, Nu', ← Nu] at this
    apply mul_left_cancel₀ hn0
    rw [mul_one]; exact this.symm
  have hw1 : w = 1 := ne_unit_eq_one Du (hw ▸ Du') hnw
  rw [hw1, mul_one] at hw
  refine ⟨hw.symm, ?_⟩
  rw [hw] at h
  exact mul_left_cancel₀ hu0 h

lemma star_mem_eS {n : ℕ} {z : ZE} (hz : z ∈ eS n) : star z ∈ eS n := by
  rw [eS, Finset.mem_image] at hz ⊢
  obtain ⟨ab, hab, rfl⟩ := hz
  refine ⟨(ab.1, -ab.2), ?_, rfl⟩
  rw [mem_cS] at hab ⊢
  obtain ⟨h1, h2⟩ := hab
  refine ⟨by simpa using h1, ?_⟩
  unfold N3 at h2 ⊢
  simp only
  omega

lemma mem_eS_of {n : ℕ} {w : ZE} (hN : Zsqrtd.norm w = n) (hD : NE w) : w ∈ eS n := by
  have h : w.re ^ 2 + 3 * w.im ^ 2 = (n : ℤ) := by rw [← hN, normE]
  exact Finset.mem_image.mpr ⟨(w.re, w.im), (mem_cS n _).mpr ⟨h, hD⟩, rfl⟩

/-! a normalized element of prime norm is a PRIME of ℤ√-3 (kernel of ℤ√-3 → ZMod p) -/
theorem prime_of_eS {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) : Prime z := by
  haveI := Fact.mk hp
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  have hz0 : z ≠ 0 := ne_ne_zero Dz
  have hzz : z * star z = ((p : ℤ) : ZE) := by rw [← Zsqrtd.norm_eq_mul_conj, Nz]
  have hN : z.re ^ 2 + 3 * z.im ^ 2 = p := by rw [← normE, Nz]
  have hb : (z.im : ZMod p) ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
    have ha : (p : ℤ) ∣ z.re := by
      have : (p : ℤ) ∣ z.re ^ 2 := ⟨1 - 3 * p * c ^ 2, by rw [hc] at hN; linear_combination hN⟩
      exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow this
    obtain ⟨e, he⟩ := ha
    rw [he, hc] at hN
    have h2 : (p : ℤ) * (p * (e ^ 2 + 3 * c ^ 2)) = p * 1 := by linear_combination hN
    have h1 := mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) h2
    have hd : (p : ℤ) ∣ 1 := ⟨_, h1.symm⟩
    have := Int.le_of_dvd one_pos hd
    have := hp.two_le
    omega
  have hN' : (z.re : ZMod p) ^ 2 + 3 * (z.im : ZMod p) ^ 2 = 0 := by
    have := congrArg (fun x : ℤ => (x : ZMod p)) hN
    push_cast at this
    rw [this]; exact ZMod.natCast_self p
  set r : ZMod p := -(z.re : ZMod p) / z.im with hr
  have hrb : r * z.im = -(z.re : ZMod p) := div_mul_cancel₀ _ hb
  have hrr : r * r = ((-3 : ℤ) : ZMod p) := by
    have h0 : (r * r + 3) * (z.im : ZMod p) ^ 2 = 0 := by
      have e : (r * r + 3) * (z.im : ZMod p) ^ 2 = (r * z.im) ^ 2 + 3 * (z.im : ZMod p) ^ 2 := by ring
      rw [e, hrb, neg_sq]; exact hN'
    rcases mul_eq_zero.mp h0 with h | h
    · push_cast; linear_combination h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hb
  let φ : ZE →+* ZMod p := Zsqrtd.lift ⟨r, hrr⟩
  have hφ : ∀ x : ZE, φ x = (x.re : ZMod p) + (x.im : ZMod p) * r := fun x => by
    simp [φ, Zsqrtd.lift_apply_apply]
  have hφz : φ z = 0 := by rw [hφ]; linear_combination hrb
  have hsz0 : star z ≠ 0 := by
    intro h; apply hz0; have := congrArg star h; simpa using this
  have key : ∀ x : ZE, φ x = 0 → z ∣ x := by
    intro x hx
    rw [hφ] at hx
    have hre0 : ((x * star z).re : ZMod p) = 0 := by
      rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]
      push_cast
      have hT : ((x.re : ZMod p) * z.re + -3 * x.im * -(z.im : ZMod p)) * (z.im : ZMod p) = 0 := by
        linear_combination ((z.re : ZMod p) * z.im) * hx - ((z.re : ZMod p) * x.im) * hrb
          + (x.im : ZMod p) * hN'
      rcases mul_eq_zero.mp hT with h | h
      · exact h
      · exact absurd h hb
    have him0 : ((x * star z).im : ZMod p) = 0 := by
      rw [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
      push_cast
      linear_combination (-(z.im : ZMod p)) * hx + (x.im : ZMod p) * hrb
    obtain ⟨c1, hc1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hre0
    obtain ⟨c2, hc2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp him0
    have hxt : x * star z = (z * ⟨c1, c2⟩) * star z := by
      rw [mul_comm z, mul_assoc, hzz]
      apply Zsqrtd.ext
      · rw [hc1]; simp [Zsqrtd.re_mul, mul_comm]
      · rw [hc2]; simp [Zsqrtd.im_mul, mul_comm]
    exact ⟨⟨c1, c2⟩, mul_right_cancel₀ hsz0 hxt⟩
  refine ⟨hz0, fun hu => ?_, fun a b hab => ?_⟩
  · have := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [Nz] at this
    have h1 : p = 1 := by simpa using this
    exact hp.one_lt.ne' h1
  · have h0 : φ (a * b) = 0 := by
      obtain ⟨c, hc⟩ := hab
      rw [hc, map_mul, hφz, zero_mul]
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (key a h)
    · exact Or.inr (key b h)

theorem eS_prime_unique {p : ℕ} (hp : p.Prime) {z z' : ZE}
    (hz : z ∈ eS p) (hz' : z' ∈ eS p) : z' = z ∨ z' = star z := by
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  obtain ⟨Nz', Dz'⟩ := eS_spec hz'
  have hpz : Prime z := prime_of_eS hp hz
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
    have := ne_unit_eq_one Dz (hw ▸ Dz') hnw
    rw [hw, this, mul_one]
  · right
    have hnw : Zsqrtd.norm w = 1 := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, Nz', ← Nz] at this
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have := ne_unit_eq_one Dz (hw ▸ ne_star Dz') hnw
    rw [this, mul_one] at hw
    rw [← hw, star_star]

lemma zE_ne_star {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) : z ≠ star z := by
  intro h
  have him : z.im = 0 := by
    have := congrArg Zsqrtd.im h
    rw [Zsqrtd.im_star] at this
    omega
  obtain ⟨Nz, -⟩ := eS_spec hz
  rw [Zsqrtd.norm_def, him] at Nz
  have hk : z.re.natAbs * z.re.natAbs = p := by
    have : z.re * z.re = (p : ℤ) := by linarith
    have h2 := congrArg Int.natAbs this
    rw [Int.natAbs_mul] at h2
    simpa using h2
  rw [← hk, Nat.prime_mul_iff] at hp
  rcases hp with ⟨hp1, h1⟩ | ⟨hp1, h1⟩ <;> (rw [h1] at hp1; exact Nat.not_prime_one hp1)

theorem c36_prime_eq_two_re {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) :
    c36 p = 2 * z.re := by
  have hsub : eS p = {z, star z} := by
    ext w
    constructor
    · intro hw
      rcases eS_prime_unique hp hz hw with h | h <;> simp [h]
    · intro hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hz
      · exact star_mem_eS hz
  rw [c36_eq_E, hsub, Finset.sum_pair (zE_ne_star hp hz), Zsqrtd.re_star]
  ring

theorem eS_ppow_form {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) :
    ∀ k : ℕ, ∀ w : ZE, w ∈ eS (p ^ k) → ∃ j m : ℕ, j + m = k ∧ w = z ^ j * star z ^ m := by
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  have hpz : Prime z := prime_of_eS hp hz
  have hzz : z * star z = ((p : ℤ) : ZE) := by rw [← Zsqrtd.norm_eq_mul_conj, Nz]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  intro k
  induction k with
  | zero =>
    intro w hw
    obtain ⟨Nw, Dw⟩ := eS_spec hw
    refine ⟨0, 0, rfl, ?_⟩
    have := ne_unit_eq_one ne_one (by simpa using Dw) (by simpa using Nw)
    simpa using this
  | succ k ih =>
    intro w hw
    obtain ⟨Nw, Dw⟩ := eS_spec hw
    have hdiv : z ∣ w * star w := by
      rw [← Zsqrtd.norm_eq_mul_conj, Nw]
      push_cast
      rw [show (p : ZE) = ((p : ℤ) : ZE) from (Int.cast_natCast p).symm, ← hzz, mul_pow]
      exact Dvd.dvd.mul_right (dvd_pow_self z (Nat.succ_ne_zero k)) _
    have normcancel : ∀ v : ZE, Zsqrtd.norm (z * v) = ((p ^ (k + 1) : ℕ) : ℤ) →
        Zsqrtd.norm v = ((p ^ k : ℕ) : ℤ) := by
      intro v hv
      rw [Zsqrtd.norm_mul, Nz] at hv
      push_cast at hv ⊢
      apply mul_left_cancel₀ hp0
      rw [hv]; ring
    rcases hpz.dvd_or_dvd hdiv with ⟨v, hv⟩ | ⟨v, hv⟩
    · have Dv : NE v := ne_div Dz (hv ▸ Dw)
      have Nv := normcancel v (hv ▸ Nw)
      obtain ⟨j, m, hjm, rfl⟩ := ih v (mem_eS_of Nv Dv)
      exact ⟨j + 1, m, by omega, by rw [hv]; ring⟩
    · have Dsw : NE (star w) := ne_star Dw
      have Dv : NE v := ne_div Dz (hv ▸ Dsw)
      have Nsw : Zsqrtd.norm (star w) = ((p ^ (k + 1) : ℕ) : ℤ) := by rw [Zsqrtd.norm_conj, Nw]
      have Nv := normcancel v (hv ▸ Nsw)
      have Nsv : Zsqrtd.norm (star v) = ((p ^ k : ℕ) : ℤ) := by rw [Zsqrtd.norm_conj, Nv]
      obtain ⟨j, m, hjm, hsv⟩ := ih (star v) (mem_eS_of Nsv (ne_star Dv))
      refine ⟨j, m + 1, by omega, ?_⟩
      have hw' : w = star z * star v := by
        have := congrArg star hv
        rw [star_star, star_mul'] at this
        rw [this]
      rw [hw', hsv]; ring

def powSumE (x y : ZE) (k : ℕ) : ZE :=
  ∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i)

lemma re_sumE (s : Finset ℕ) (f : ℕ → ZE) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

lemma ne_pow {z : ZE} (hz : NE z) (n : ℕ) : NE (z ^ n) := by
  induction n with
  | zero => simpa using ne_one
  | succ n ih => rw [pow_succ]; exact ne_mul ih hz

theorem towerE_inj {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) (k : ℕ) :
    Set.InjOn (fun j => z ^ j * star z ^ (k - j)) (Finset.range (k + 1) : Set ℕ) := by
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  have hpz : Prime z := prime_of_eS hp hz
  have hz0 : z ≠ 0 := hpz.ne_zero
  have hsz0 : star z ≠ 0 := by
    intro h; apply hz0; have := congrArg star h; simpa using this
  have key : ∀ i j, i < j → j ≤ k → z ^ i * star z ^ (k - i) ≠ z ^ j * star z ^ (k - j) := by
    intro i j hij hjk heq
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    have e1 : k - i = (k - (i + (d + 1))) + (d + 1) := by omega
    rw [e1, pow_add, pow_add] at heq
    have hc : z ^ i * star z ^ (k - (i + (d + 1))) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ hsz0)
    have heq2 : (z ^ i * star z ^ (k - (i + (d + 1)))) * star z ^ (d + 1)
        = (z ^ i * star z ^ (k - (i + (d + 1)))) * z ^ (d + 1) := by
      linear_combination heq
    have hpow := mul_left_cancel₀ hc heq2
    have hdvd : z ∣ star z := by
      apply hpz.dvd_of_dvd_pow (n := d + 1)
      rw [hpow]; exact dvd_pow_self z (Nat.succ_ne_zero d)
    obtain ⟨u, hu⟩ := hdvd
    have hnu : Zsqrtd.norm u = 1 := by
      have := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul] at this
      have hn0 : Zsqrtd.norm z ≠ 0 := by rw [Nz]; exact_mod_cast hp.ne_zero
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have hu1 := ne_unit_eq_one Dz (hu ▸ ne_star Dz) hnu
    rw [hu1, mul_one] at hu
    exact zE_ne_star hp hz hu.symm
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (key i j h (by omega))
  · exact h
  · exact absurd hij.symm (key j i h (by omega))

theorem eS_ppow_eq {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) (k : ℕ) :
    eS (p ^ k) = (Finset.range (k + 1)).image (fun j => z ^ j * star z ^ (k - j)) := by
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨j, m, hjm, rfl⟩ := eS_ppow_form hp hz k w hw
    exact ⟨j, Finset.mem_range.mpr (by omega), by rw [show k - j = m by omega]⟩
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    apply mem_eS_of
    · have hn : ∀ (x : ZE) (n : ℕ), Zsqrtd.norm (x ^ n) = (Zsqrtd.norm x) ^ n :=
        fun x n => map_pow Zsqrtd.normMonoidHom x n
      rw [Zsqrtd.norm_mul, hn, hn, Zsqrtd.norm_conj, Nz]
      push_cast
      rw [← pow_add, show j + (k - j) = k by omega]
    · exact ne_mul (ne_pow Dz j) (ne_pow (ne_star Dz) (k - j))

theorem c36_ppow_split {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) (k : ℕ) :
    c36 (p ^ k) = (powSumE z (star z) k).re := by
  rw [c36_eq_E, eS_ppow_eq hp hz k, Finset.sum_image (towerE_inj hp hz k), powSumE, re_sumE]

lemma powSumE_succ (x y : ZE) (k : ℕ) :
    powSumE x y (k + 1) = x ^ (k + 1) + y * powSumE x y k := by
  unfold powSumE
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have : k + 1 - i = (k - i) + 1 := by omega
  rw [this, pow_succ]
  ring

lemma powSumE_rec (x y : ZE) (k : ℕ) :
    powSumE x y (k + 2) = (x + y) * powSumE x y (k + 1) - x * y * powSumE x y k := by
  rw [powSumE_succ x y (k + 1), powSumE_succ x y k]; ring

theorem c36_split_rec {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) (k : ℕ) :
    c36 (p ^ (k + 2)) = c36 p * c36 (p ^ (k + 1)) - (p : ℤ) * c36 (p ^ k) := by
  obtain ⟨Nz, -⟩ := eS_spec hz
  have hsum : z + star z = ((2 * z.re : ℤ) : ZE) := by
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_star, Zsqrtd.im_star] <;> ring
  have hprod : z * star z = ((p : ℤ) : ZE) := by
    rw [← Zsqrtd.norm_eq_mul_conj, Nz]
  have hre : ∀ (c : ℤ) (X : ZE), ((c : ZE) * X).re = c * X.re := by
    intro c X; simp [Zsqrtd.re_mul]
  rw [c36_ppow_split hp hz, c36_ppow_split hp hz, c36_ppow_split hp hz, c36_prime_eq_two_re hp hz,
    powSumE_rec, hsum, hprod, Zsqrtd.re_sub, hre, hre]

theorem c36_rep_exists (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (h3 : p % 3 = 1) :
    ∃ a b : ℤ, a ^ 2 + 3 * b ^ 2 = p ∧ a % 3 = 1 := by
  obtain ⟨γ, hγ1, hinj, hsum⟩ := c36_exists_gen p
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 3 with hmdef
  have hm : p - 1 = 3 * m := by omega
  have hm0 : 0 < m := by omega
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hγ1
    exact zero_ne_one hγ1
  have hω3 : (γ ^ m) ^ 3 = 1 := by rw [← pow_mul, mul_comm, ← hm, hγ1]
  have hω1 : γ ^ m ≠ 1 := by
    intro h
    have := hinj m 0 (by omega) (by omega) (by rw [pow_zero]; exact h)
    omega
  set U : ℕ → ℤ := fun k => T36 p ((γ ^ k) ^ 2) with hU
  have hper : ∀ k, U (k + 3) = U k := by
    intro k
    simp only [hU]
    rw [show (γ ^ (k + 3)) ^ 2 = γ ^ 6 * (γ ^ k) ^ 2 by ring, T36_twist6 p _ γ hγ0]
  have hper2 : ∀ k, U (k + 3) ^ 2 = U k ^ 2 := fun k => by rw [hper]
  have e1 := hsum (fun s => T36 p (s ^ 2))
  rw [U36_sum p hp2, hm] at e1
  have e1' := c36_sum_period3 U hper m
  simp only [hU] at e1'
  rw [e1'] at e1
  have e2 := hsum (fun s => T36 p (s ^ 2) ^ 2)
  rw [U36_sq_sum p hp2 hω3 hω1, hm] at e2
  have e2' := c36_sum_period3 (fun k => U k ^ 2) hper2 m
  simp only [hU] at e2'
  rw [e2'] at e2
  have h00 : T36 p ((0 : ZMod p) ^ 2) = 0 := by
    rw [show (0 : ZMod p) ^ 2 = 0 by ring]; exact T36_zero p hp2
  simp only [h00, zero_add, pow_zero, one_pow, pow_one] at e1 e2
  set A := T36 p 1
  set B := T36 p (γ ^ 2)
  set C := T36 p ((γ ^ 2) ^ 2)
  have hpm : (p : ℤ) - 1 = 3 * m := by
    have : ((p - 1 : ℕ) : ℤ) = ((3 * m : ℕ) : ℤ) := by rw [hm]
    push_cast [Nat.cast_sub hp.out.one_le] at this; linarith
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
  have s1 : A + B + C = 0 := by
    have : (m : ℤ) * (A + B + C) = m * 0 := by linarith
    exact mul_left_cancel₀ hmz this
  have s2 : A ^ 2 + B ^ 2 + C ^ 2 = 6 * p := by
    have : (m : ℤ) * (A ^ 2 + B ^ 2 + C ^ 2) = m * (6 * p) := by rw [hpm] at e2; linarith
    exact mul_left_cancel₀ hmz this
  have hC : C = -A - B := by linarith
  rw [hC] at s2
  have hq : A ^ 2 + A * B + B ^ 2 = 3 * p := by nlinarith
  have hA2 : A % 2 = 0 := T36_one_even p hp2 hω3 hω1
  obtain ⟨X, hX⟩ := T36_one_mod3 p γ hγ1 hsum m hm
  set a := -(A / 2) with ha
  have hAa : A = -2 * a := by omega
  have hkey : (B - a) ^ 2 + 3 * a ^ 2 = 3 * p := by rw [hAa] at hq; linear_combination hq
  have h3d : (3 : ℤ) ∣ (B - a) := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨(p : ℤ) - a ^ 2, by linear_combination hkey⟩
  obtain ⟨b, hb⟩ := h3d
  have hab : a ^ 2 + 3 * b ^ 2 = p := by
    rw [hb] at hkey
    have : (3 : ℤ) * (a ^ 2 + 3 * b ^ 2) = 3 * p := by linear_combination hkey
    exact mul_left_cancel₀ (by norm_num) this
  have ha3 : a % 3 = 1 := by omega
  exact ⟨a, b, hab, ha3⟩

theorem exists_eS_split {p : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) : ∃ z, z ∈ eS p := by
  haveI := Fact.mk hp
  have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  obtain ⟨a, b, hab, ha⟩ := c36_rep_exists p hp5 h1
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpar : (a + b) % 2 = 1 := by
    obtain ⟨k1, e1⟩ := Int.even_mul_pred_self a
    obtain ⟨k2, e2⟩ := Int.even_mul_pred_self b
    have : a + b = (p : ℤ) - 2 * b - 2 * k1 - 6 * k2 := by linear_combination hab - e1 - 3 * e2
    omega
  exact ⟨_, Finset.mem_image_of_mem toE ((mem_cS p (a, b)).mpr ⟨hab, ha, hpar⟩)⟩

theorem sum_im_eS (n : ℕ) : ∑ w ∈ eS n, w.im = 0 := by
  have h : ∑ w ∈ eS n, w.im = ∑ w ∈ eS n, (star w).im := by
    apply Finset.sum_nbij' star star
    · intro w hw; exact star_mem_eS hw
    · intro w hw; exact star_mem_eS hw
    · intro w _; simp
    · intro w _; simp
    · intro w _; simp
  simp only [Zsqrtd.im_star, Finset.sum_neg_distrib] at h
  linarith

theorem c36_mul_of_split {m n : ℕ} (hmn : Nat.Coprime m n)
    (hsurj : ∀ w ∈ eS (m * n), ∃ u ∈ eS m, ∃ v ∈ eS n, w = u * v) :
    c36 (m * n) = c36 m * c36 n := by
  have hset : eS (m * n) = (eS m ×ˢ eS n).image (fun uv => uv.1 * uv.2) := by
    ext w
    rw [Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨u, hu, v, hv, rfl⟩ := hsurj w hw
      exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, huv, rfl⟩
      rw [Finset.mem_product] at huv
      obtain ⟨Nu, Du⟩ := eS_spec huv.1
      obtain ⟨Nv, Dv⟩ := eS_spec huv.2
      apply mem_eS_of _ (ne_mul Du Dv)
      rw [Zsqrtd.norm_mul, Nu, Nv]; push_cast; ring
  have hinj : Set.InjOn (fun uv : ZE × ZE => uv.1 * uv.2) (eS m ×ˢ eS n : Finset _) := by
    rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at huv huv'
    obtain ⟨e1, e2⟩ := mul_injective_ne hmn huv.1 huv'.1 huv.2 huv'.2 h
    rw [e1, e2]
  rw [c36_eq_E, hset, Finset.sum_image hinj, Finset.sum_product, c36_eq_E, c36_eq_E,
    Finset.sum_mul_sum]
  have him := sum_im_eS n
  have hterm : ∀ u v : ZE, (u * v).re = u.re * v.re - 3 * (u.im * v.im) := by
    intro u v; rw [Zsqrtd.re_mul]; ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, him, mul_zero, Finset.sum_const_zero,
    sub_zero]

lemma ne_norm {w : ZE} (hD : NE w) : Zsqrtd.norm w % 2 = 1 ∧ Zsqrtd.norm w % 3 = 1 := by
  unfold NE N3 at hD
  obtain ⟨h3, h2⟩ := hD
  rw [normE]
  obtain ⟨s, hs⟩ : ∃ s, w.re = 3 * s + 1 := ⟨w.re / 3, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, w.re + w.im = 2 * u + 1 := ⟨(w.re + w.im) / 2, by omega⟩
  have e1 : w.re ^ 2 + 3 * w.im ^ 2 = 3 * (3 * s ^ 2 + 2 * s + w.im ^ 2) + 1 := by rw [hs]; ring
  have hre : w.re = 2 * u + 1 - w.im := by linarith
  have e2 : w.re ^ 2 + 3 * w.im ^ 2 = 2 * (2 * u ^ 2 + 2 * u - 2 * u * w.im - w.im + 2 * w.im ^ 2) + 1 := by
    rw [hre]; ring
  constructor
  · rw [e2]; omega
  · rw [e1]; omega

theorem eS_split : ∀ m n : ℕ, Nat.Coprime m n → ∀ w ∈ eS (m * n),
    ∃ u ∈ eS m, ∃ v ∈ eS n, w = u * v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n hmn w hw
  obtain ⟨Nw, Dw⟩ := eS_spec hw
  have hodd := (ne_norm Dw).1
  have hodd3 := (ne_norm Dw).2
  rw [Nw] at hodd hodd3
  have peel : ∀ (q : ℕ) (π w' : ZE), π ∈ eS q → q ∣ m → 1 < q → w = π * w' → NE w' →
      ∃ u ∈ eS m, ∃ v ∈ eS n, w = u * v := by
    intro q π w' hπ hqm hq1 hwe Dw'
    obtain ⟨Nπ, Dπ⟩ := eS_spec hπ
    obtain ⟨m', rfl⟩ := hqm
    have hm'0 : m' ≠ 0 := by rintro rfl; simp at hodd
    have hm'lt : m' < q * m' := by
      have : 0 < m' := Nat.pos_of_ne_zero hm'0
      nlinarith
    have Nw' : Zsqrtd.norm w' = ((m' * n : ℕ) : ℤ) := by
      have h := congrArg Zsqrtd.norm hwe
      rw [Zsqrtd.norm_mul, Nπ, Nw] at h
      push_cast at h ⊢
      have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      apply mul_left_cancel₀ hq0
      linear_combination -h
    obtain ⟨u', hu', v, hv, rfl⟩ :=
      ih m' hm'lt n (Nat.Coprime.coprime_mul_left hmn) w' (mem_eS_of Nw' Dw')
    obtain ⟨Nu', Du'⟩ := eS_spec hu'
    refine ⟨π * u', mem_eS_of ?_ (ne_mul Dπ Du'), v, hv, by rw [hwe]; ring⟩
    rw [Zsqrtd.norm_mul, Nπ, Nu']; push_cast; ring
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp at hodd
    · exact ⟨1, mem_eS_of (by simp) ne_one, w, by simpa using hw, by ring⟩
  · have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm : m.minFac ∣ m := Nat.minFac_dvd m
    set p := m.minFac with hpdef
    have hmn2 : (m * n) % 2 = 1 := by omega
    have hmn3 : (m * n) % 3 = 1 := by omega
    have hp2 : p ≠ 2 := by
      intro h2
      have h2m : 2 ∣ m * n := Dvd.dvd.mul_right (h2 ▸ hpm) n
      omega
    have hp3 : p ≠ 3 := by
      intro h3
      have h3m : 3 ∣ m * n := Dvd.dvd.mul_right (h3 ▸ hpm) n
      omega
    have h13 : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 3 this with h | h <;> omega
      omega
    rcases h13 with h1 | h3
    · obtain ⟨z, hz⟩ := exists_eS_split hp h1
      obtain ⟨Nz, Dz⟩ := eS_spec hz
      have hpz : Prime z := prime_of_eS hp hz
      have hzp : z ∣ ((p : ℤ) : ZE) :=
        ⟨star z, by rw [← Zsqrtd.norm_eq_mul_conj, Nz]⟩
      have hdiv : z ∣ w * star w := by
        rw [← Zsqrtd.norm_eq_mul_conj, Nw]
        obtain ⟨k, hk⟩ := hpm
        rw [hk]
        have : (((p * k * n : ℕ) : ℤ) : ZE) = ((p : ℤ) : ZE) * (((k * n : ℕ) : ℤ) : ZE) := by
          push_cast; ring
        rw [this]
        exact Dvd.dvd.mul_right hzp _
      rcases hpz.dvd_or_dvd hdiv with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact peel p z v hz hpm hp.one_lt hv (ne_div Dz (hv ▸ Dw))
      · have Dv : NE v := ne_div Dz (hv ▸ ne_star Dw)
        have hw' : w = star z * star v := by
          have := congrArg star hv
          rw [star_star, star_mul'] at this
          exact this
        exact peel p (star z) (star v) (star_mem_eS hz) hpm hp.one_lt hw' (ne_star Dv)
    · haveI := Fact.mk hp
      have hpodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · exact absurd h hp2
        · exact h
      have hsq : w.re ^ 2 + 3 * w.im ^ 2 = ((m * n : ℕ) : ℤ) := by rw [← Nw, normE]
      have hdvd : (p : ℤ) ∣ w.re ^ 2 + 3 * w.im ^ 2 := by
        rw [hsq]; obtain ⟨k, hk⟩ := hpm; rw [hk]; push_cast; exact ⟨k * n, by ring⟩
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert3_dvd h3 hp2 hdvd
      set w0 : ZE := ⟨-a, -b⟩ with hw0
      set π : ZE := ⟨-(p : ℤ), 0⟩ with hπdef
      have hwe : w = π * w0 := by
        apply Zsqrtd.ext <;> simp [hπdef, hw0, Zsqrtd.re_mul, Zsqrtd.im_mul, ha, hb]
      have Dπ : NE π := by
        unfold NE N3; simp only [hπdef]; omega
      have Nπ : Zsqrtd.norm π = ((p ^ 2 : ℕ) : ℤ) := by
        rw [Zsqrtd.norm_def]; simp only [hπdef]; push_cast; ring
      have hp2m : p ^ 2 ∣ m := by
        have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) := by
          rw [← Nw, hwe, Zsqrtd.norm_mul, Nπ]; exact dvd_mul_right _ _
        have h2 : p ^ 2 ∣ m * n := Int.natCast_dvd_natCast.mp h1
        exact (Nat.Coprime.pow_left 2 (Nat.Coprime.coprime_dvd_left hpm hmn)).dvd_of_dvd_mul_right h2
      exact peel (p ^ 2) π w0 (mem_eS_of Nπ Dπ) hp2m (by nlinarith [hp.two_le]) hwe
        (ne_div Dπ (hwe ▸ Dw))

theorem c36_mul {m n : ℕ} (hmn : Nat.Coprime m n) : c36 (m * n) = c36 m * c36 n :=
  c36_mul_of_split hmn (eS_split m n hmn)

/-! TARGET 1 -/
def c36A : ArithmeticFunction ℤ := ⟨fun n => c36 n, c36_two_dvd (dvd_zero 2)⟩

theorem c36A_isMultiplicative : c36A.IsMultiplicative := by
  refine ⟨by show c36 1 = 1; exact c36_one, fun {m n} hmn => ?_⟩
  show c36 (m * n) = c36 m * c36 n
  exact c36_mul hmn

/-! TARGET 2 -/
theorem c36_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    c36A (p ^ (k + 2)) = c36A p * c36A (p ^ (k + 1)) -
      (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c36A (p ^ k) := by
  show c36 (p ^ (k + 2)) = c36 p * c36 (p ^ (k + 1)) -
      (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c36 (p ^ k)
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb]
    rcases hb with rfl | rfl
    · rw [c36_two_dvd (dvd_pow_self 2 (by omega)), c36_two_dvd (dvd_refl 2)]; ring
    · rw [c36_three_dvd (dvd_pow_self 3 (by omega)), c36_three_dvd (dvd_refl 3)]; ring
  · rw [if_neg hb]
    push_neg at hb
    have h13 : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 3 this with h | h
        · omega
        · exact hb.2 h.symm
      omega
    rcases h13 with h1 | h3
    · obtain ⟨z, hz⟩ := exists_eS_split hp h1
      exact c36_split_rec hp hz k
    · haveI := Fact.mk hp
      rw [c36_inert_step h3 hb.1, c36_inert p h3]
      ring

#print axioms c36A_isMultiplicative
#print axioms c36_rec
