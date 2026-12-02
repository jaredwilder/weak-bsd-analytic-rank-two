

/- ===================== 36a2 (C15) and 36a4 (C135): rank 0 and L = L(36a1) ===================== -/
open IsDedekindDomain IsDiscreteValuationRing WithZero Finset

def C15Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -15, 22⟩
def C135Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -135, -594⟩

namespace C15R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := C15Q.toAffine

/-- pulled back from 36a1 by the 2-isogeny u = x - 2 : (u, y) ↦ (y²/(4u²) - 1, y(-3-u²)/(8u²)) -/
theorem rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 - 15 * x + 22) :
    (x = 2 ∧ y = 0) ∨ (x = -1 ∧ (y = 6 ∨ y = -6)) ∨ (x = 3 ∧ (y = 2 ∨ y = -2)) := by
  by_cases hu : x - 2 = 0
  · left
    have hx : x = 2 := by linarith
    subst hx
    refine ⟨rfl, ?_⟩
    have : y ^ 2 = 0 := by linear_combination h
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  · right
    have hd : 4 * (x - 2) ^ 2 ≠ 0 := mul_ne_zero four_ne_zero (pow_ne_zero 2 hu)
    have hY : (y * (-3 - (x - 2) ^ 2) / (8 * (x - 2) ^ 2)) ^ 2 =
        (y ^ 2 / (4 * (x - 2) ^ 2) - 1) ^ 3 + 1 := by
      rw [div_pow, mul_pow, h]; field_simp; ring
    rcases C36D.rat_points _ _ hY with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exfalso
      have e1 : y ^ 2 / (4 * (x - 2) ^ 2) = 0 := by linarith
      rw [div_eq_iff hd] at e1
      have hQ : (x - 2) * (x ^ 2 + 2 * x - 11) = 0 := by linear_combination e1 - h
      rcases mul_eq_zero.1 hQ with h0 | h0
      · exact hu h0
      · exact C36D.rat_sq_ne_three ((x + 1) / 2) (by linear_combination (1 / 4 : ℚ) * h0)
    · have e1 : y ^ 2 / (4 * (x - 2) ^ 2) = 1 := by linarith
      rw [div_eq_iff hd] at e1
      have hQ : (x - 2) * ((x - 3) * (x + 1)) = 0 := by linear_combination e1 - h
      rcases mul_eq_zero.1 hQ with h0 | h0
      · exact absurd h0 hu
      rcases mul_eq_zero.1 h0 with h0 | h0
      · right
        have hx : x = 3 := by linarith
        subst hx
        refine ⟨rfl, ?_⟩
        have : (y - 2) * (y + 2) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h2 | h2
        · left; linarith
        · right; linarith
      · left
        have hx : x = -1 := by linarith
        subst hx
        refine ⟨rfl, ?_⟩
        have : (y - 6) * (y + 6) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h2 | h2
        · left; linarith
        · right; linarith
    · exfalso
      have e1 : y ^ 2 / (4 * (x - 2) ^ 2) = 3 := by linarith
      rw [div_eq_iff hd] at e1
      have hQ : (x - 2) * (x ^ 2 - 10 * x + 13) = 0 := by linear_combination e1 - h
      rcases mul_eq_zero.1 hQ with h0 | h0
      · exact hu h0
      · exact C36D.rat_sq_ne_three ((x - 5) / 2) (by linear_combination (1 / 4 : ℚ) * h0)

/-- the six rational points of 36a2 -/
def S : Finset (Option (ℚ × ℚ)) :=
  {none, some (2, 0), some (-1, 6), some (-1, -6), some (3, 2), some (3, -2)}

def g : E.Point → {o : Option (ℚ × ℚ) // o ∈ S}
  | .zero => ⟨none, by simp [S]⟩
  | @Point.some _ _ _ x y h => ⟨some (x, y), by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E, C15Q] at he
      rcases rat_points x y (by linear_combination he) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp [S]⟩

theorem g_inj : Function.Injective g := by
  intro P Q hPQ
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · simp only [g, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

instance : Finite E.Point := Finite.of_injective g g_inj

theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P
end C15R

namespace C135R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := C135Q.toAffine

/-- pulled back from 36a3 (y² = x³ - 27) by the 2-isogeny u = x + 6 :
(u, y) ↦ (y²/(4u²) + 3, y(-27-u²)/(8u²)) -/
theorem rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 - 135 * x - 594) : x = -6 ∧ y = 0 := by
  by_cases hu : x + 6 = 0
  · have hx : x = -6 := by linarith
    subst hx
    refine ⟨rfl, ?_⟩
    have : y ^ 2 = 0 := by linear_combination h
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  · exfalso
    have hd : 4 * (x + 6) ^ 2 ≠ 0 := mul_ne_zero four_ne_zero (pow_ne_zero 2 hu)
    have hY : (y * (-27 - (x + 6) ^ 2) / (8 * (x + 6) ^ 2)) ^ 2 =
        (y ^ 2 / (4 * (x + 6) ^ 2) + 3) ^ 3 - 27 := by
      rw [div_pow, mul_pow, h]; field_simp; ring
    obtain ⟨h1, _⟩ := C27R.rat_points _ _ hY
    have e1 : y ^ 2 / (4 * (x + 6) ^ 2) = 0 := by linarith
    rw [div_eq_iff hd] at e1
    have hQ : (x + 6) * (x ^ 2 - 6 * x - 99) = 0 := by linear_combination e1 - h
    rcases mul_eq_zero.1 hQ with h0 | h0
    · exact hu h0
    · exact C36D.rat_sq_ne_three ((x - 3) / 6) (by linear_combination (1 / 36 : ℚ) * h0)

def S : Finset (Option (ℚ × ℚ)) := {none, some (-6, 0)}

def g : E.Point → {o : Option (ℚ × ℚ) // o ∈ S}
  | .zero => ⟨none, by simp [S]⟩
  | @Point.some _ _ _ x y h => ⟨some (x, y), by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E, C135Q] at he
      obtain ⟨rfl, rfl⟩ := rat_points x y (by linear_combination he)
      simp [S]⟩

theorem g_inj : Function.Injective g := by
  intro P Q hPQ
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · simp only [g, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

instance : Finite E.Point := Finite.of_injective g g_inj

theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P
end C135R

/- ---------- the 2-isogeny character-sum identity over F_p ---------- -/

theorem isog_inv_pt {F : Type*} [Field F] {a b : F} (hb : b ≠ 0) (h2inv : (2 : F) * 2⁻¹ = 1)
    (X w : F) (hw : w ^ 2 = (X - a) ^ 2 - 4 * b) :
    (X - a + w) * 2⁻¹ ≠ 0 ∧ b / ((X - a + w) * 2⁻¹) = (X - a - w) * 2⁻¹ := by
  have key : (X - a - w) * 2⁻¹ * ((X - a + w) * 2⁻¹) = b := by
    linear_combination (-((2 : F)⁻¹) ^ 2) * hw + b * (1 + 2 * (2 : F)⁻¹) * h2inv
  have hu : (X - a + w) * 2⁻¹ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at key; exact hb key.symm
  exact ⟨hu, by rw [div_eq_iff hu]; exact key.symm⟩

theorem isog_sum (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a b : ZMod p) (hb : b ≠ 0) :
    ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + a * u ^ 2 + b * u) =
      ∑ X : ZMod p, quadraticChar (ZMod p) (X ^ 3 - 2 * a * X ^ 2 + (a ^ 2 - 4 * b) * X) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')
  have h2inv : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  have L : ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + a * u ^ 2 + b * u) =
      ∑ u ∈ univ.filter (fun u : ZMod p => u ≠ 0), quadraticChar (ZMod p) (u + a + b / u) := by
    rw [← Finset.sum_filter_of_ne (p := fun u : ZMod p => u ≠ 0)
      (fun u _ h => by rintro rfl; simp at h)]
    refine sum_congr rfl fun u hu => ?_
    have hu : u ≠ 0 := (mem_filter.1 hu).2
    rw [show u ^ 3 + a * u ^ 2 + b * u = u ^ 2 * (u + a + b / u) by field_simp <;> ring, map_mul,
      quadraticChar_sq_one' hu, one_mul]
  have P : ∑ xw ∈ univ.filter (fun xw : ZMod p × ZMod p => xw.2 ^ 2 = (xw.1 - a) ^ 2 - 4 * b),
      quadraticChar (ZMod p) xw.1 =
      ∑ X : ZMod p, quadraticChar (ZMod p) X * (quadraticChar (ZMod p) ((X - a) ^ 2 - 4 * b) + 1) := by
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun X _ => ?_
    rw [← sum_filter]; dsimp only; rw [sum_const, nsmul_eq_mul, mul_comm, ← quadraticChar_card_sqrts hF]
    first
      | rfl
      | (congr 2; ext w; simp)
      | simp [Set.toFinset_setOf]
  have B : ∑ u ∈ univ.filter (fun u : ZMod p => u ≠ 0), quadraticChar (ZMod p) (u + a + b / u) =
      ∑ xw ∈ univ.filter (fun xw : ZMod p × ZMod p => xw.2 ^ 2 = (xw.1 - a) ^ 2 - 4 * b),
        quadraticChar (ZMod p) xw.1 := by
    refine Finset.sum_nbij' (fun u => (u + a + b / u, u - b / u))
      (fun xw => (xw.1 - a + xw.2) * 2⁻¹) ?_ ?_ ?_ ?_ (fun u _ => rfl)
    · intro u hu
      have hu : u ≠ 0 := (mem_filter.1 hu).2
      simp only [mem_filter, mem_univ, true_and]
      field_simp; ring
    · intro xw hxw
      have hw : xw.2 ^ 2 = (xw.1 - a) ^ 2 - 4 * b := (mem_filter.1 hxw).2
      simp only [mem_filter, mem_univ, true_and]
      exact (isog_inv_pt hb h2inv xw.1 xw.2 hw).1
    · intro u hu
      have hu : u ≠ 0 := (mem_filter.1 hu).2
      try simp only
      linear_combination u * h2inv
    · intro xw hxw
      have hw : xw.2 ^ 2 = (xw.1 - a) ^ 2 - 4 * b := (mem_filter.1 hxw).2
      obtain ⟨-, hbu⟩ := isog_inv_pt hb h2inv xw.1 xw.2 hw
      try simp only
      rw [hbu]
      ext
      · simp only; linear_combination (xw.1 - a) * h2inv
      · simp only; linear_combination xw.2 * h2inv
  have R : ∑ X : ZMod p, quadraticChar (ZMod p) (X ^ 3 - 2 * a * X ^ 2 + (a ^ 2 - 4 * b) * X) =
      ∑ X : ZMod p, quadraticChar (ZMod p) X * (quadraticChar (ZMod p) ((X - a) ^ 2 - 4 * b) + 1) := by
    simp only [mul_add, mul_one, sum_add_distrib, quadraticChar_sum_zero hF, add_zero]
    refine sum_congr rfl fun X _ => ?_
    rw [show X ^ 3 - 2 * a * X ^ 2 + (a ^ 2 - 4 * b) * X = X * ((X - a) ^ 2 - 4 * b) by ring, map_mul]
  rw [R, ← P, L, B]

theorem c15_three_ne (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 :=
  fun h => c27_neg3_ne p hp5 (by rw [h, neg_zero])

theorem c15_sum (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 15 * x + 22) =
      ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + 1) := by
  have hp2 : p ≠ 2 := by omega
  have I := isog_sum p hp2 (-3) 3 (c15_three_ne p hp5)
  calc ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 15 * x + 22)
      = ∑ X : ZMod p, quadraticChar (ZMod p) (X ^ 3 - 2 * (-3) * X ^ 2 + ((-3) ^ 2 - 4 * 3) * X) :=
        Fintype.sum_equiv (Equiv.subRight (2 : ZMod p)) _ _ (fun x => by
          show _ = quadraticChar (ZMod p) ((x - 2) ^ 3 - 2 * (-3) * (x - 2) ^ 2 + ((-3) ^ 2 - 4 * 3) * (x - 2))
          congr 1; ring)
    _ = ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + (-3) * u ^ 2 + 3 * u) := I.symm
    _ = ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + 1) :=
        (Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun x => by
          show quadraticChar (ZMod p) (x ^ 3 + 1) = quadraticChar (ZMod p) ((x + 1) ^ 3 + (-3) * (x + 1) ^ 2 + 3 * (x + 1))
          congr 1; ring)).symm

theorem c135_sum (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 135 * x - 594) =
      quadraticChar (ZMod p) (-3) * ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 - 15 * u + 22) := by
  have hn := c27_neg3_ne p hp5
  rw [mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft₀ (-3) hn) _ _ fun t => ?_).symm
  show _ = quadraticChar (ZMod p) (((-3) * t) ^ 3 - 135 * ((-3) * t) - 594)
  rw [show ((-3 : ZMod p) * t) ^ 3 - 135 * ((-3) * t) - 594 =
      (-3) ^ 2 * ((-3) * (t ^ 3 - 15 * t + 22)) by ring, map_mul,
    quadraticChar_sq_one' hn, one_mul, map_mul]

theorem c15_cnt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 15 * xy.1 + 22).card : ℤ) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 - 15 * x + 22) + 1) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hF (x ^ 3 - 15 * x + 22), Set.toFinset_setOf]
  push_cast [card_filter]
  rfl

theorem c135_cnt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 135 * xy.1 - 594).card : ℤ) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 - 135 * x - 594) + 1) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hF (x ^ 3 - 135 * x - 594), Set.toFinset_setOf]
  push_cast [card_filter]
  rfl

theorem c15_count_eq (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 15 * xy.1 + 22).card =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card := by
  have hp2 : p ≠ 2 := by omega
  have e : ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 15 * xy.1 + 22).card : ℤ) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card := by
    rw [c15_cnt p hp2, c27_cnt p hp2, sum_add_distrib, sum_add_distrib, c15_sum p hp5]
  exact_mod_cast e

theorem c135_count_eq (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 135 * xy.1 - 594).card =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card := by
  have hp2 : p ≠ 2 := by omega
  rw [← c27_count_eq p hp5]
  have e : ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 135 * xy.1 - 594).card : ℤ) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-27)).card := by
    rw [c135_cnt p hp2, c27_cnt p hp2, sum_add_distrib, sum_add_distrib, c135_sum p hp5,
      c15_sum p hp5, c27_sum p hp5]
  exact_mod_cast e

/- ---------- bad primes: not multiplicative from (v(Δ), v(c₄)) = (exp(-n), exp(-m)), n ≤ 3m ---------- -/
section c15red
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem nm_not_mult_vc (W : WeierstrassCurve K) (n m : ℤ) (hnm : n ≤ 3 * m)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-n))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-m))
    (C : WeierstrassCurve.VariableChange K)
    (hc' : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).c₄ = 1) :
    ¬ HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ < 1 := by
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc] at hc'
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hΔ]
  set x := HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ)
  have hx4 : x ^ 4 = exp m := by
    have e : exp (-m) * exp m = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
    calc x ^ 4 = x ^ 4 * (exp (-m) * exp m) := by rw [e, mul_one]
      _ = (x ^ 4 * exp (-m)) * exp m := by rw [mul_assoc]
      _ = exp m := by rw [hc', one_mul]
  have hx12 : x ^ 12 = exp ((3 : ℕ) • m) := by
    rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, hx4, ← WithZero.exp_nsmul]
  rw [hx12, ← WithZero.exp_add, not_lt, ← WithZero.exp_zero]
  exact WithZero.exp_le_exp.2 (by rw [nsmul_eq_mul]; push_cast; omega)

theorem nm_not_mult_minimal (W : WeierstrassCurve K) (n m : ℤ) (hnm : n ≤ 3 * m)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-n))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-m)) :
    ¬ (W.minimal R).HasMultiplicativeReduction R := fun h =>
  nm_not_mult_vc R W n m hnm hΔ hc _ h.multiplicativeReduction h.badReduction
end c15red

/- ---------- C15Q: local data and L-coefficients ---------- -/
theorem C15Q_Δ : C15Q.Δ = 6912 := by
  simp [C15Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem C15Q_c₄ : C15Q.c₄ = 720 := by
  simp [C15Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

instance C15_isIntegral (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (w.adicCompletionIntegers ℚ) (C15Q.baseChange (w.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -15, 22⟩, by
    ext <;> simp [C15Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)⟩⟩

theorem C15_hm (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((6912 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
  intro h
  have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 8 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 3
      ∈ w.asIdeal := by
    push_cast at h ⊢; norm_num at h ⊢; exact h
  rcases w.isPrime.mem_or_mem h' with a | a
  · exact h2 (w.isPrime.mem_of_pow_mem 8 a)
  · exact h3 (w.isPrime.mem_of_pow_mem 3 a)

theorem C15_good (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((C15Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ) := by
  have hm := C15_hm w h2 h3
  have hΔ : HeightOneSpectrum.valuation (w.adicCompletion ℚ)
      (maximalIdeal (w.adicCompletionIntegers ℚ)) (C15Q.baseChange (w.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C15Q_Δ]
    simpa using dvr_val_unit w hm
  have hm' := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm'

open WeierstrassCurve IsDedekindDomain in
theorem C15_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((C15Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 15 * xy.1 + 22).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have hgood := C15_good w hodd h3n
  have hm := C15_hm w hodd h3n
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, -15, 22⟩
  have hEq : W'.baseChange K = C15Q.baseChange K := by
    ext <;> simp [W', C15Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -15, 22⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)
  have h64p : (6912 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((2 ^ 8 * 3 ^ 3 : ℕ) : ZMod p) = 0 := by
      push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases (Nat.Prime.dvd_mul hpF.out).1 h0 with d | d
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow d))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_three).1 (hpF.out.dvd_of_dvd_pow d))
  have hEΔ : E.Δ = 6912 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit h64p)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact h64p this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((C15Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C15Q_Δ]
    simpa using dvr_val_unit w hm
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((C15Q.baseChange K).minimal R).reduction R).toAffine.Point =
      Nat.card (((W'.baseChange K).minimal R).reduction R).toAffine.Point := by rw [hEq]
  have M : Nat.card ((W'.map (IsLocalRing.residue R)).map
      (iso : IsLocalRing.ResidueField R →+* ZMod p)).toAffine.Point = Nat.card E.toAffine.Point := by
    rw [hmapE]
  refine L.trans ((J.trans T).trans (M.trans ?_))
  rw [card_point_eq_equation_succ E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  apply Finset.filter_congr
  intro xy _
  simp [E, WeierstrassCurve.Affine.equation_iff]
  try (constructor <;> intro h <;> linear_combination h)

theorem C15_hprime (p : ℕ) [hpF : Fact p.Prime] (hp5 : 5 ≤ p) :
    C15Q.LFunction p = (p : ℤ) -
      ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 15 * xy.1 + 22).card : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2 := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3 := hnot 3 Nat.prime_three (Ne.symm hp3)
  have h := WeierstrassCurve.LFunction_apply_prime_of_good C15Q v (C15_good v h2 h3)
  rw [hpv] at h
  have hc := C15_red_count_ge5 p hp2 hp3
  simp only at hc
  rw [h, hc]
  push_cast
  ring

theorem C15_vals_two (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C15Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(8 : ℤ)) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C15Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-(4 : ℤ)) := by
  have h3 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
    have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h5 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = 1 := by
    have := dvr_val_unit v (s := 5) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h2 := dvr_val_two v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, C15Q_Δ,
    C15Q_c₄, map_ofNat]
  constructor
  · rw [show (6912 : v.adicCompletion ℚ) = 2 ^ 8 * 3 ^ 3 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
    norm_num
  · rw [show (720 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 2 * 5 by norm_num, map_mul, map_mul,
      map_pow, map_pow, h2, h3, h5, one_pow, mul_one, mul_one, ← WithZero.exp_nsmul]
    norm_num

theorem C15_vals_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C15Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(3 : ℤ)) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C15Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-(2 : ℤ)) := by
  have h2 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = 1 := by
    have := dvr_val_unit v (s := 2) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h5 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = 1 := by
    have := dvr_val_unit v (s := 5) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h3 := dvr_val_three v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, C15Q_Δ,
    C15Q_c₄, map_ofNat]
  constructor
  · rw [show (6912 : v.adicCompletion ℚ) = 2 ^ 8 * 3 ^ 3 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
    norm_num
  · rw [show (720 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 2 * 5 by norm_num, map_mul, map_mul,
      map_pow, map_pow, h2, h3, h5, one_pow, one_mul, mul_one, ← WithZero.exp_nsmul]
    norm_num

theorem C15_local_of_val (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n m : ℤ)
    (hn : ¬ (12 : ℤ) ∣ n) (hnm : n ≤ 3 * m)
    (hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C15Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-n))
    (hc : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C15Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-m)) (k : ℕ) (hk : 1 ≤ k) :
    (C15Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 := by
  have hm := nm_not_mult_minimal (v.adicCompletionIntegers ℚ) _ n m hnm hΔ hc
  refine WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_good_minimal_gen _ _ n hn hΔ) hm (fun h => hm h.toHasMultiplicativeReduction) ?_ k hk
  rw [card_residueField_adicCompletionIntegers_rat]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt

theorem C15_LFunction_ppow_of_local (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p)
    (hloc : ∀ k, 1 ≤ k → (C15Q.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0)
    (k : ℕ) (hk : 1 ≤ k) : C15Q.LFunction (p ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht k]
  · have := hloc k hk
    rwa [hcard v, hpv] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => C15Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw j hj
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨i, hi⟩
    rw [hcard w] at hi
    have hwp := (Rat.HeightOneSpectrum.primesEquiv w).2
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hp.one_lt
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ p ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hpv.symm)))

theorem C15_LFunction_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (k : ℕ) (hk : 1 ≤ k) :
    C15Q.LFunction (p ^ k) = 0 := by
  rcases hp with rfl | rfl
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp2]; rfl
    exact C15_LFunction_ppow_of_local 2 Nat.prime_two v hp2
      (fun j hj => C15_local_of_val v 8 4 (by decide) (by norm_num) (C15_vals_two v hv).1
        (C15_vals_two v hv).2 j hj) k hk
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    have hp3 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp3]; rfl
    exact C15_LFunction_ppow_of_local 3 Nat.prime_three v hp3
      (fun j hj => C15_local_of_val v 3 2 (by decide) (by norm_num) (C15_vals_three v hv).1
        (C15_vals_three v hv).2 j hj) k hk

theorem C15_LFunction_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    C15Q.LFunction (p ^ (k + 2)) =
      C15Q.LFunction p * C15Q.LFunction (p ^ (k + 1)) -
        (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * C15Q.LFunction (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb, C15_LFunction_bad p hb (k + 2) (by omega), C15_LFunction_bad p hb (k + 1) (by omega)]; simp
  · rw [if_neg hb]
    push_neg at hb
    set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      intro q hq hqp hd
      rw [int_mem_place_iff, hpv] at hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 (by exact_mod_cast hd)).symm
    have h2 := hnot 2 Nat.prime_two (Ne.symm hb.1)
    have h3 := hnot 3 Nat.prime_three (Ne.symm hb.2)
    have := WeierstrassCurve.LFunction_rec_of_good C15Q v (C15_good v h2 h3) k
    simpa only [hpv] using this

theorem C15_LFunction_eq (n : ℕ) : C15Q.LFunction n = C36Q.LFunction n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative C15Q)
    (WeierstrassCurve.LFunction_isMultiplicative C36Q)
    (fun p => if p = 2 ∨ p = 3 then 0 else (p : ℤ)) ?_ (fun p hp k => C15_LFunction_rec p hp k)
    (fun p hp k => C36_LFunction_rec C36_LFunction_bad p hp k)
  · rw [h]
  · intro p hp
    haveI := Fact.mk hp
    by_cases hb : p = 2 ∨ p = 3
    · have a := C15_LFunction_bad p hb 1 le_rfl
      have b := C36_LFunction_bad p hb 1 le_rfl
      rw [pow_one] at a b
      rw [a, b]
    · have hp5 : 5 ≤ p := by
        by_contra hlt
        have h2 := hp.two_le
        have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
        rcases this with rfl | rfl | rfl
        · exact hb (Or.inl rfl)
        · exact hb (Or.inr rfl)
        · exact absurd hp (by norm_num)
      rw [C15_hprime p hp5, (c36_hprime_ge5 p hp5).trans (c36_prime p hp5), c15_count_eq p hp5]

/- ---------- C135Q: local data and L-coefficients ---------- -/
theorem C135Q_Δ : C135Q.Δ = 5038848 := by
  simp [C135Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem C135Q_c₄ : C135Q.c₄ = 6480 := by
  simp [C135Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

instance C135_isIntegral (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (w.adicCompletionIntegers ℚ) (C135Q.baseChange (w.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -135, -594⟩, by
    ext <;> simp [C135Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)⟩⟩

theorem C135_hm (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((5038848 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
  intro h
  have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 8 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 9
      ∈ w.asIdeal := by
    push_cast at h ⊢; norm_num at h ⊢; exact h
  rcases w.isPrime.mem_or_mem h' with a | a
  · exact h2 (w.isPrime.mem_of_pow_mem 8 a)
  · exact h3 (w.isPrime.mem_of_pow_mem 9 a)

theorem C135_good (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((C135Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ) := by
  have hm := C135_hm w h2 h3
  have hΔ : HeightOneSpectrum.valuation (w.adicCompletion ℚ)
      (maximalIdeal (w.adicCompletionIntegers ℚ)) (C135Q.baseChange (w.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C135Q_Δ]
    simpa using dvr_val_unit w hm
  have hm' := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm'

open WeierstrassCurve IsDedekindDomain in
theorem C135_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((C135Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 135 * xy.1 - 594).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have hgood := C135_good w hodd h3n
  have hm := C135_hm w hodd h3n
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, -135, -594⟩
  have hEq : W'.baseChange K = C135Q.baseChange K := by
    ext <;> simp [W', C135Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -135, -594⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)
  have h64p : (5038848 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((2 ^ 8 * 3 ^ 9 : ℕ) : ZMod p) = 0 := by
      push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases (Nat.Prime.dvd_mul hpF.out).1 h0 with d | d
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow d))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_three).1 (hpF.out.dvd_of_dvd_pow d))
  have hEΔ : E.Δ = 5038848 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit h64p)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact h64p this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((C135Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C135Q_Δ]
    simpa using dvr_val_unit w hm
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((C135Q.baseChange K).minimal R).reduction R).toAffine.Point =
      Nat.card (((W'.baseChange K).minimal R).reduction R).toAffine.Point := by rw [hEq]
  have M : Nat.card ((W'.map (IsLocalRing.residue R)).map
      (iso : IsLocalRing.ResidueField R →+* ZMod p)).toAffine.Point = Nat.card E.toAffine.Point := by
    rw [hmapE]
  refine L.trans ((J.trans T).trans (M.trans ?_))
  rw [card_point_eq_equation_succ E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  apply Finset.filter_congr
  intro xy _
  simp [E, WeierstrassCurve.Affine.equation_iff]
  try (constructor <;> intro h <;> linear_combination h)

theorem C135_hprime (p : ℕ) [hpF : Fact p.Prime] (hp5 : 5 ≤ p) :
    C135Q.LFunction p = (p : ℤ) -
      ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 135 * xy.1 - 594).card : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2 := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3 := hnot 3 Nat.prime_three (Ne.symm hp3)
  have h := WeierstrassCurve.LFunction_apply_prime_of_good C135Q v (C135_good v h2 h3)
  rw [hpv] at h
  have hc := C135_red_count_ge5 p hp2 hp3
  simp only at hc
  rw [h, hc]
  push_cast
  ring

theorem C135_vals_two (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C135Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(8 : ℤ)) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C135Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-(4 : ℤ)) := by
  have h3 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
    have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h5 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = 1 := by
    have := dvr_val_unit v (s := 5) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h2 := dvr_val_two v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, C135Q_Δ,
    C135Q_c₄, map_ofNat]
  constructor
  · rw [show (5038848 : v.adicCompletion ℚ) = 2 ^ 8 * 3 ^ 9 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
    norm_num
  · rw [show (6480 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 4 * 5 by norm_num, map_mul, map_mul,
      map_pow, map_pow, h2, h3, h5, one_pow, mul_one, mul_one, ← WithZero.exp_nsmul]
    norm_num

theorem C135_vals_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C135Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(9 : ℤ)) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C135Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-(4 : ℤ)) := by
  have h2 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = 1 := by
    have := dvr_val_unit v (s := 2) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h5 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = 1 := by
    have := dvr_val_unit v (s := 5) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h3 := dvr_val_three v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, C135Q_Δ,
    C135Q_c₄, map_ofNat]
  constructor
  · rw [show (5038848 : v.adicCompletion ℚ) = 2 ^ 8 * 3 ^ 9 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
    norm_num
  · rw [show (6480 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 4 * 5 by norm_num, map_mul, map_mul,
      map_pow, map_pow, h2, h3, h5, one_pow, one_mul, mul_one, ← WithZero.exp_nsmul]
    norm_num

theorem C135_local_of_val (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n m : ℤ)
    (hn : ¬ (12 : ℤ) ∣ n) (hnm : n ≤ 3 * m)
    (hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C135Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-n))
    (hc : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C135Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-m)) (k : ℕ) (hk : 1 ≤ k) :
    (C135Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 := by
  have hm := nm_not_mult_minimal (v.adicCompletionIntegers ℚ) _ n m hnm hΔ hc
  refine WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_good_minimal_gen _ _ n hn hΔ) hm (fun h => hm h.toHasMultiplicativeReduction) ?_ k hk
  rw [card_residueField_adicCompletionIntegers_rat]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt

theorem C135_LFunction_ppow_of_local (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p)
    (hloc : ∀ k, 1 ≤ k → (C135Q.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0)
    (k : ℕ) (hk : 1 ≤ k) : C135Q.LFunction (p ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht k]
  · have := hloc k hk
    rwa [hcard v, hpv] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => C135Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw j hj
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨i, hi⟩
    rw [hcard w] at hi
    have hwp := (Rat.HeightOneSpectrum.primesEquiv w).2
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hp.one_lt
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ p ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hpv.symm)))

theorem C135_LFunction_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (k : ℕ) (hk : 1 ≤ k) :
    C135Q.LFunction (p ^ k) = 0 := by
  rcases hp with rfl | rfl
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp2]; rfl
    exact C135_LFunction_ppow_of_local 2 Nat.prime_two v hp2
      (fun j hj => C135_local_of_val v 8 4 (by decide) (by norm_num) (C135_vals_two v hv).1
        (C135_vals_two v hv).2 j hj) k hk
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    have hp3 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp3]; rfl
    exact C135_LFunction_ppow_of_local 3 Nat.prime_three v hp3
      (fun j hj => C135_local_of_val v 9 4 (by decide) (by norm_num) (C135_vals_three v hv).1
        (C135_vals_three v hv).2 j hj) k hk

theorem C135_LFunction_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    C135Q.LFunction (p ^ (k + 2)) =
      C135Q.LFunction p * C135Q.LFunction (p ^ (k + 1)) -
        (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * C135Q.LFunction (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb, C135_LFunction_bad p hb (k + 2) (by omega), C135_LFunction_bad p hb (k + 1) (by omega)]; simp
  · rw [if_neg hb]
    push_neg at hb
    set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      intro q hq hqp hd
      rw [int_mem_place_iff, hpv] at hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 (by exact_mod_cast hd)).symm
    have h2 := hnot 2 Nat.prime_two (Ne.symm hb.1)
    have h3 := hnot 3 Nat.prime_three (Ne.symm hb.2)
    have := WeierstrassCurve.LFunction_rec_of_good C135Q v (C135_good v h2 h3) k
    simpa only [hpv] using this

theorem C135_LFunction_eq (n : ℕ) : C135Q.LFunction n = C36Q.LFunction n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative C135Q)
    (WeierstrassCurve.LFunction_isMultiplicative C36Q)
    (fun p => if p = 2 ∨ p = 3 then 0 else (p : ℤ)) ?_ (fun p hp k => C135_LFunction_rec p hp k)
    (fun p hp k => C36_LFunction_rec C36_LFunction_bad p hp k)
  · rw [h]
  · intro p hp
    haveI := Fact.mk hp
    by_cases hb : p = 2 ∨ p = 3
    · have a := C135_LFunction_bad p hb 1 le_rfl
      have b := C36_LFunction_bad p hb 1 le_rfl
      rw [pow_one] at a b
      rw [a, b]
    · have hp5 : 5 ≤ p := by
        by_contra hlt
        have h2 := hp.two_le
        have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
        rcases this with rfl | rfl | rfl
        · exact hb (Or.inl rfl)
        · exact hb (Or.inr rfl)
        · exact absurd hp (by norm_num)
      rw [C135_hprime p hp5, (c36_hprime_ge5 p hp5).trans (c36_prime p hp5), c135_count_eq p hp5]

#print axioms C15R.rank_zero
#print axioms C135R.rank_zero
#print axioms C15_LFunction_eq
#print axioms C135_LFunction_eq
