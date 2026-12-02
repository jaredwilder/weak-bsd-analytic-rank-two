
/-! ## E9 arithmetic: Mathlib's coefficients of y^2 = x^3 - 9x are χ12 · c32. -/

namespace E9L
open IsDedekindDomain IsDiscreteValuationRing WithZero

/-! ### χ12 is completely multiplicative -/

def chi12N (a : ℕ) : ℤ := if a = 1 ∨ a = 11 then 1 else if a = 5 ∨ a = 7 then -1 else 0

lemma chi12_eq (n : ℕ) : chi12 n = chi12N (n % 12) := by
  unfold chi12 chi12Z chi12N
  split_ifs <;> omega

lemma chi12N_mul : ∀ a b : Fin 12, chi12N ((a.val * b.val) % 12) = chi12N a.val * chi12N b.val := by
  decide

lemma chi12_mul (m n : ℕ) : chi12 (m * n) = chi12 m * chi12 n := by
  rw [chi12_eq, chi12_eq, chi12_eq, Nat.mul_mod]
  exact chi12N_mul ⟨m % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨n % 12, Nat.mod_lt _ (by norm_num)⟩

lemma prime_mod12 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2' : ¬ 2 ∣ p := fun hd => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd).symm
  have h3' : ¬ 3 ∣ p := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd).symm
  omega

lemma chi12_prime_pm (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : chi12 p = 1 ∨ chi12 p = -1 := by
  rw [chi12_eq]
  rcases prime_mod12 p hp h2 h3 with h | h | h | h <;> rw [h] <;> decide

lemma chi12_pow_succ_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (j : ℕ) : chi12 (p ^ (j + 1)) = 0 := by
  rw [pow_succ, chi12_mul]
  rcases hp with rfl | rfl <;> simp [chi12_eq, chi12N]

/-! ### χ12(p) = (3/p), the Legendre symbol, at every prime p ≥ 5 -/

lemma qc3_11 : quadraticChar (ZMod 3) (((1 : ℤ) : ZMod 3) * ((1 : ℕ) : ZMod 3)) = 1 := by decide
lemma qc3_12 : quadraticChar (ZMod 3) (((1 : ℤ) : ZMod 3) * ((2 : ℕ) : ZMod 3)) = -1 := by decide
lemma qc3_m1 : quadraticChar (ZMod 3) (((-1 : ℤ) : ZMod 3) * ((1 : ℕ) : ZMod 3)) = -1 := by decide
lemma qc3_m2 : quadraticChar (ZMod 3) (((-1 : ℤ) : ZMod 3) * ((2 : ℕ) : ZMod 3)) = 1 := by decide

theorem q3 (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) :
    quadraticChar (ZMod p) 3 = if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h := quadraticChar_odd_prime hch (p := 3) (by norm_num) (by rw [ZMod.ringChar_zmod_n]; omega)
  rw [ZMod.card] at h
  have h3c : ((3 : ℕ) : ZMod p) = 3 := by norm_num
  rw [h3c] at h
  rw [h]
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h <;> omega
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : ¬ 3 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Fact.out : p.Prime)).1 hd; omega
    omega
  have hp3 : ((p : ℕ) : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
  rw [hp3]
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4]
    rcases h3 with h3 | h3 <;> rw [h3]
    · rw [if_pos (by omega)]; exact qc3_11
    · rw [if_neg (by omega)]; exact qc3_12
  · rw [ZMod.χ₄_nat_three_mod_four h4]
    rcases h3 with h3 | h3 <;> rw [h3]
    · rw [if_neg (by omega)]; exact qc3_m1
    · rw [if_pos (by omega)]; exact qc3_m2

theorem chi12_eq_legendre (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    chi12 p = quadraticChar (ZMod p) 3 := by
  rw [q3 p h5, chi12_eq]
  rcases prime_mod12 p hp.out (by omega) (by omega) with h | h | h | h <;> rw [h] <;> decide

/-! ### the point count of y^2 = x^3 - 9x over F_p is the 3-twist of the 32a count -/

open Finset in
theorem card_affine_E9 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 9 * xy.1)).card : ℤ)
      = p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 9 * x) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - 9 * x)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 - 9 * x) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 - 9 * x)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 9 * xy.1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - 9 * x)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  simp [ZMod.card]; ring

theorem count_twist (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    (p : ℤ) - ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 9 * xy.1)).card : ℤ)
      = chi12 p * hc p := by
  have hp2 : p ≠ 2 := by omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 h0
    omega
  have hS9 : S p 9 = quadraticChar (ZMod p) 3 * S p 1 := by
    have := S_congruent_twist p 3 h3
    norm_num at this
    exact this
  have hhc : hc p = - S p 1 := by
    have a := hcA6_odd_prime p hp2
    have b := card_affine_E32_jacobsthal p hp2
    rw [show hcA6 p = hc p from rfl] at a
    unfold S
    simp only [one_mul]
    linarith
  have hcnt := card_affine_E9 p hp2
  have hS : S p 9 = ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 9 * x) := rfl
  rw [hcnt, ← hS, hS9, hhc, chi12_eq_legendre p h5]
  ring

/-! ### E9 over ℚ: discriminant 2^6 3^6, c4 = 2^4 3^3 -/

def E9Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -9, 0⟩

theorem E9Q_Δ : E9Q.Δ = 46656 := by
  simp only [E9Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem E9Q_c₄ : E9Q.c₄ = 432 := by
  simp only [E9Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

instance E9_isIntegral (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (w.adicCompletionIntegers ℚ) (E9Q.baseChange (w.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -9, 0⟩, by
    ext <;> simp [E9Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> first | rfl | (congr 1; norm_num) | norm_num | (simp only [map_neg, map_ofNat]) | (rw [map_ofNat]) | (rw [map_ofNat, map_ofNat]) | norm_cast⟩⟩

theorem not_in_of_23 (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((46656 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
  intro h
  have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6
      ∈ w.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
  rcases w.isPrime.mem_or_mem h' with h2' | h3'
  · exact h2 (w.isPrime.mem_of_pow_mem 6 h2')
  · exact h3 (w.isPrime.mem_of_pow_mem 6 h3')

theorem E9_good_away_from_6 (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hΔ6 : ((46656 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((E9Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ) := by
  have hΔ : HeightOneSpectrum.valuation (w.adicCompletion ℚ)
      (maximalIdeal (w.adicCompletionIntegers ℚ)) (E9Q.baseChange (w.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E9Q_Δ]
    have := dvr_val_unit w hΔ6
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

open WeierstrassCurve in
theorem E9_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E9Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 9 * xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have hΔ6 := not_in_of_23 w hodd h3n
  have hgood := E9_good_away_from_6 w hΔ6
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, -9, 0⟩
  have hEq : W'.baseChange K = E9Q.baseChange K := by
    ext <;> simp [W', E9Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> first | rfl | (rw [map_ofNat]) | (congr 1; norm_num) | norm_num | (simp only [map_neg, map_ofNat]) | (rw [map_ofNat, map_ofNat]) | norm_cast
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -9, 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map] <;> first | rfl | (rw [map_ofNat, map_ofNat]) | (rw [map_ofNat]) | (simp only [map_neg, map_ofNat]) | norm_num | norm_cast
  have h64p : (46656 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((2 ^ 6 * 3 ^ 6 : ℕ) : ZMod p) = 0 := by
      push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases (Nat.Prime.dvd_mul hpF.out).1 h0 with d | d
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow d))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_three).1 (hpF.out.dvd_of_dvd_pow d))
  have hEΔ : E.Δ = 46656 := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit h64p)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact h64p this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((E9Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E9Q_Δ]
    simpa using dvr_val_unit w hΔ6
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((E9Q.baseChange K).minimal R).reduction R).toAffine.Point =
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

/-! ### Mathlib's a_p(E9) = χ12(p) · c32(p) at every prime p ≥ 5 -/

theorem E9_hprime_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp5 : 5 ≤ p) : E9Q.LFunction p = chi12 p * hc p := by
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
  have h := WeierstrassCurve.LFunction_apply_prime_of_good E9Q v (E9_good_away_from_6 v (not_in_of_23 v h2 h3))
  rw [hpv] at h
  have hc := E9_red_count_ge5 p hp2 hp3
  simp only at hc
  rw [h, hc, ← count_twist p hp5]
  push_cast
  ring

/-! ### bad primes 2 and 3: additive reduction, so a(p^k) = 0 -/

theorem pow4_ne_exp3 (x : ℤᵐ⁰) : x ^ 4 ≠ exp (3 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := (3 : ℤ))).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    rw [nsmul_eq_mul] at this
    push_cast at this
    omega

section red3
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem not_mult_c4_val3_vc (W : WeierstrassCurve K)
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-3 : ℤ))
    (C : WeierstrassCurve.VariableChange K)
    (hc' : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).c₄ = 1) : False := by
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc] at hc'
  apply pow4_ne_exp3 (HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ))
  have e : exp (-3 : ℤ) * exp (3 : ℤ) = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
  calc _ = HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ) ^ 4 *
        (exp (-3 : ℤ) * exp (3 : ℤ)) := by rw [e, mul_one]
    _ = exp (3 : ℤ) := by rw [← mul_assoc, hc', one_mul]

theorem not_mult_minimal_c4_val3 (W : WeierstrassCurve K)
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-3 : ℤ)) :
    ¬ (W.minimal R).HasMultiplicativeReduction R := fun h =>
  not_mult_c4_val3_vc R W hc _ h.multiplicativeReduction
end red3

theorem val_two_at3 (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = 1 := by
  have := dvr_val_unit v (s := 2) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
  simpa using this

theorem val_three_at2 (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
  have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
  simpa using this

theorem E9_vals_two (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E9Q.baseChange (v.adicCompletion ℚ)).Δ = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E9Q.baseChange (v.adicCompletion ℚ)).c₄ = exp (-4 : ℤ) := by
  have h3 := val_three_at2 v hv
  have h2 := dvr_val_two v hv
  constructor
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E9Q_Δ, map_ofNat]
    rw [show (46656 : v.adicCompletion ℚ) = 2 ^ 6 * 3 ^ 6 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
    norm_num
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, E9Q_c₄, map_ofNat]
    rw [show (432 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
    norm_num

theorem E9_vals_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E9Q.baseChange (v.adicCompletion ℚ)).Δ = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E9Q.baseChange (v.adicCompletion ℚ)).c₄ = exp (-3 : ℤ) := by
  have h2 := val_two_at3 v hv
  have h3 := dvr_val_three v hv
  constructor
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E9Q_Δ, map_ofNat]
    rw [show (46656 : v.adicCompletion ℚ) = 2 ^ 6 * 3 ^ 6 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
    norm_num
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, E9Q_c₄, map_ofNat]
    rw [show (432 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
    norm_num

theorem LFunction_ppow_of_local (W : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p)
    (hloc : ∀ k, 1 ≤ k → (W.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0)
    (k : ℕ) (hk : 1 ≤ k) : W.LFunction (p ^ k) = 0 := by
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
      (fun w => w.adicCompletion ℚ) (fun w => W.baseChange (w.adicCompletion ℚ)) hq ?_ n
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

theorem E9_LFunction_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (k : ℕ) (hk : 1 ≤ k) :
    E9Q.LFunction (p ^ k) = 0 := by
  have hq1 : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := fun v => by
    rw [card_residueField_adicCompletionIntegers_rat]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt
  rcases hp with rfl | rfl
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp2]; rfl
    have hvals := E9_vals_two v hv
    have hg := not_good_minimal_gen (v.adicCompletionIntegers ℚ) _ 6 (by decide) hvals.1
    have hm := not_hasMultiplicativeReduction_minimal (v.adicCompletionIntegers ℚ) _ hvals.1 hvals.2
    exact LFunction_ppow_of_local E9Q 2 Nat.prime_two v hp2
      (fun j hj => WeierstrassCurve.localEulerFactor_ppow_of_additive _ _ hg hm
        (fun h => hm h.toHasMultiplicativeReduction) (hq1 v) j hj) k hk
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    have hp3 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp3]; rfl
    have hvals := E9_vals_three v hv
    have hg := not_good_minimal_gen (v.adicCompletionIntegers ℚ) _ 6 (by decide) hvals.1
    have hm := not_mult_minimal_c4_val3 (v.adicCompletionIntegers ℚ) _ hvals.2
    exact LFunction_ppow_of_local E9Q 3 Nat.prime_three v hp3
      (fun j hj => WeierstrassCurve.localEulerFactor_ppow_of_additive _ _ hg hm
        (fun h => hm h.toHasMultiplicativeReduction) (hq1 v) j hj) k hk

/-! ### the Hecke recursion on both sides, and wall A -/

theorem E9_LFunction_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    E9Q.LFunction (p ^ (k + 2)) =
      E9Q.LFunction p * E9Q.LFunction (p ^ (k + 1)) -
        (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * E9Q.LFunction (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb, E9_LFunction_bad p hb (k + 2) (by omega), E9_LFunction_bad p hb (k + 1) (by omega)]; simp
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
    have := WeierstrassCurve.LFunction_rec_of_good E9Q v (E9_good_away_from_6 v (not_in_of_23 v h2 h3)) k
    simpa only [hpv] using this

theorem quadratic_twist_hecke_rec' (c : ℕ → ℤ) (χ : ℕ → ℤ) (hχ : ∀ m n, χ (m * n) = χ m * χ n)
    (p : ℕ) (w : ℤ) (hq : χ p = 1 ∨ χ p = -1)
    (hrec : ∀ k, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - w * c (p ^ k)) (k : ℕ) :
    χ (p ^ (k + 2)) * c (p ^ (k + 2)) =
      (χ p * c p) * (χ (p ^ (k + 1)) * c (p ^ (k + 1))) - w * (χ (p ^ k) * c (p ^ k)) := by
  have hsq : χ p ^ 2 = 1 := by rcases hq with h | h <;> rw [h] <;> norm_num
  have e1 : χ (p ^ (k + 2)) = χ p * χ (p ^ (k + 1)) := by
    rw [show p ^ (k + 2) = p * p ^ (k + 1) by ring, hχ]
  have e2 : χ (p ^ (k + 1)) = χ p * χ (p ^ k) := by
    rw [show p ^ (k + 1) = p * p ^ k by ring, hχ]
  rw [hrec k, e1, e2]
  linear_combination (-w * χ (p ^ k) * c (p ^ k)) * hsq

theorem c9_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    c9 (p ^ (k + 2)) = c9 p * c9 (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c9 (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb]
    have h1 : chi12 p = 0 := by simpa using chi12_pow_succ_bad p hb 0
    have h2 : chi12 (p ^ (k + 2)) = 0 := chi12_pow_succ_bad p hb (k + 1)
    unfold c9
    rw [h1, h2]; ring
  · rw [if_neg hb]
    push_neg at hb
    have hp2 : p ≠ 2 := hb.1
    exact quadratic_twist_hecke_rec' hc chi12 chi12_mul p p (chi12_prime_pm p hp hb.1 hb.2)
      (hc_rec_odd p hp hp2) k

def c9A : ArithmeticFunction ℤ := ⟨fun n => c9 n, c9_zero⟩

theorem c9A_apply (n : ℕ) : c9A n = c9 n := rfl

theorem c9A_isMultiplicative : c9A.IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · rw [c9A_apply]; unfold c9; rw [hc_one]; decide
  · rw [c9A_apply, c9A_apply, c9A_apply]
    unfold c9
    rw [chi12_mul, hc_mul hmn]; ring

theorem E9_wallA (n : ℕ) : E9Q.LFunction n = c9 n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative E9Q) c9A_isMultiplicative
    (fun p => if p = 2 ∨ p = 3 then 0 else (p : ℤ)) ?_ (fun p hp k => E9_LFunction_rec p hp k)
    (fun p hp k => by simp only [c9A_apply]; exact c9_rec p hp k)
  · rw [h]; rfl
  · intro p hp
    rw [c9A_apply]
    by_cases hb : p = 2 ∨ p = 3
    · have e := E9_LFunction_bad p hb 1 le_rfl
      rw [pow_one] at e
      rw [e]
      have h1 : chi12 p = 0 := by simpa using chi12_pow_succ_bad p hb 0
      unfold c9; rw [h1]; ring
    · push_neg at hb
      haveI : Fact p.Prime := ⟨hp⟩
      have h5 : 5 ≤ p := by
        have := hp.two_le
        rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h | h
        · exact absurd h hb.1
        · exact absurd h hb.2
        · exfalso; subst h; exact absurd hp (by decide)
        · exact h
      exact E9_hprime_ge5 p h5

/-- Mathlib's L-series of E9 IS the χ12-twisted 32a Dirichlet series. -/
theorem E9_LSeries_eq (s : ℂ) :
    (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.LSeries s =
      LSeries (fun n => ((chi12 n * hc n : ℤ) : ℂ)) s := by
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  show ((E9Q.LFunction n : ℤ) : ℂ) = _
  rw [E9_wallA n]
  rfl

end E9L

/-- THE TARGET: the completed L-function of y^2 = x^3 - 9x, entire, equal to Mathlib's L-series on Re s > 3/2. -/
theorem E9_LFunction_match : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → L s = (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.LSeries s := by
  obtain ⟨L, hd, hm⟩ := E9L.E9_analytic
  exact ⟨L, hd, fun s hs => by rw [hm s hs, E9L.E9_LSeries_eq s]⟩

#print axioms E9L.E9_wallA
#print axioms E9_LFunction_match
