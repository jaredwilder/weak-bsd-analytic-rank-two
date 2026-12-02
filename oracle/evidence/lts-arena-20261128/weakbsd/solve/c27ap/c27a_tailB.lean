

/- ===================== C27: y^2 = x^3 - 27 has the same L-coefficients as 36a1 ===================== -/
open Finset

theorem c27_neg3_ne (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) : (-3 : ZMod p) ≠ 0 := by
  intro h
  have h3 : ((3 : ℕ) : ZMod p) = 0 := by
    have := congrArg Neg.neg h; push_cast; simpa using this
  rw [ZMod.natCast_eq_zero_iff] at h3
  have := Nat.le_of_dvd (by norm_num) h3; omega

theorem c27_chi_neg3 (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (h3 : p % 3 = 1) :
    quadraticChar (ZMod p) (-3) = 1 := by
  obtain ⟨γ, hγ1, hinj, -⟩ := c36_exists_gen p
  have hm3 : (p - 1) / 3 * 3 = p - 1 := by omega
  have hω3 : (γ ^ ((p - 1) / 3)) ^ 3 = 1 := by rw [← pow_mul, hm3, hγ1]
  have hω1 : γ ^ ((p - 1) / 3) ≠ 1 := by
    intro h
    have := hinj ((p - 1) / 3) 0 (by omega) (by omega) (by rw [pow_zero]; exact h)
    omega
  set ω := γ ^ ((p - 1) / 3)
  have hq : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hω1
    · exact h
  have hsq : (2 * ω + 1) ^ 2 = -3 := by linear_combination 4 * hq
  have hne : 2 * ω + 1 ≠ 0 := by
    intro h; apply c27_neg3_ne p hp5; rw [← hsq, h]; ring
  rw [← hsq]; exact quadraticChar_sq_one' hne

theorem c27_cnt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b : ZMod p) :
    ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + b).card : ℤ) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + b) + 1) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hF (x ^ 3 + b), Set.toFinset_setOf]
  push_cast [card_filter]
  rfl

theorem c27_sum (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (-27)) =
      quadraticChar (ZMod p) (-3) * ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + 1) := by
  have hn := c27_neg3_ne p hp5
  rw [mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft₀ (-3) hn) _ _ fun t => ?_).symm
  show _ = quadraticChar (ZMod p) (((-3) * t) ^ 3 + (-27))
  rw [show ((-3 : ZMod p) * t) ^ 3 + (-27) = (-3) ^ 2 * ((-3) * (t ^ 3 + 1)) by ring, map_mul,
    quadraticChar_sq_one' hn, one_mul, map_mul]

theorem c27_count_eq (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-27)).card =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card := by
  have hp2 : p ≠ 2 := by omega
  have e : ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-27)).card : ℤ) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card := by
    rw [c27_cnt p hp2, c27_cnt p hp2, sum_add_distrib, sum_add_distrib, c27_sum p hp5]
    have h : p % 3 = 1 ∨ p % 3 = 2 := by
      have : ¬ 3 ∣ p := by
        intro h3
        rcases hp.out.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
      omega
    rcases h with h | h
    · rw [c27_chi_neg3 p hp5 h, one_mul]
    · have hc := card_inert p h
      have := c27_cnt p hp2 1
      rw [hc, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at this
      have hS : ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + 1) = 0 := by linarith
      rw [hS]; simp
  exact_mod_cast e

open IsDedekindDomain IsDiscreteValuationRing WithZero

def C27Q : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, -27⟩

theorem C27Q_Δ : C27Q.Δ = -314928 := by
  simp [C27Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem C27Q_c₄ : C27Q.c₄ = 0 := by
  simp [C27Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

instance C27_isIntegral (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (w.adicCompletionIntegers ℚ) (C27Q.baseChange (w.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, 0, -27⟩, by
    ext <;> simp [C27Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)⟩⟩

theorem C27_hm (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((-314928 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
  intro h
  have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 4 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 9
      ∈ w.asIdeal := by
    have := w.asIdeal.neg_mem h; push_cast at this ⊢; norm_num at this ⊢; exact this
  rcases w.isPrime.mem_or_mem h' with a | a
  · exact h2 (w.isPrime.mem_of_pow_mem 4 a)
  · exact h3 (w.isPrime.mem_of_pow_mem 9 a)

theorem C27_good (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((C27Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ) := by
  have hm := C27_hm w h2 h3
  have hΔ : HeightOneSpectrum.valuation (w.adicCompletion ℚ)
      (maximalIdeal (w.adicCompletionIntegers ℚ)) (C27Q.baseChange (w.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C27Q_Δ]
    simpa using dvr_val_unit w hm
  have hm' := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm'

open WeierstrassCurve IsDedekindDomain in
theorem C27_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((C27Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-27)).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have hgood := C27_good w hodd h3n
  have hm := C27_hm w hodd h3n
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, 0, -27⟩
  have hEq : W'.baseChange K = C27Q.baseChange K := by
    ext <;> simp [W', C27Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 0, -27⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)
  have h64p : (-314928 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((2 ^ 4 * 3 ^ 9 : ℕ) : ZMod p) = 0 := by
      have : (314928 : ZMod p) = 0 := by simpa using congrArg Neg.neg h
      push_cast; norm_num; exact this
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases (Nat.Prime.dvd_mul hpF.out).1 h0 with d | d
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow d))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_three).1 (hpF.out.dvd_of_dvd_pow d))
  have hEΔ : E.Δ = -314928 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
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
  haveI : (((C27Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C27Q_Δ]
    simpa using dvr_val_unit w hm
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((C27Q.baseChange K).minimal R).reduction R).toAffine.Point =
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

theorem C27_hprime (p : ℕ) [hpF : Fact p.Prime] (hp5 : 5 ≤ p) :
    C27Q.LFunction p = (p : ℤ) -
      ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-27)).card : ℤ) := by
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
  have h := WeierstrassCurve.LFunction_apply_prime_of_good C27Q v (C27_good v h2 h3)
  rw [hpv] at h
  have hc := C27_red_count_ge5 p hp2 hp3
  simp only at hc
  rw [h, hc]
  push_cast
  ring

theorem C27_Δval_two (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C27Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(4 : ℤ)) := by
  have h3 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
    have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h2 := dvr_val_two v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C27Q_Δ, map_neg, map_ofNat]
  rw [show (314928 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 9 by norm_num, Valuation.map_neg, map_mul,
    map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
  norm_num

theorem C27_Δval_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C27Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(9 : ℤ)) := by
  have h2 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = 1 := by
    have := dvr_val_unit v (s := 2) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h3 := dvr_val_three v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C27Q_Δ, map_neg, map_ofNat]
  rw [show (314928 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 9 by norm_num, Valuation.map_neg, map_mul,
    map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
  norm_num

theorem C27_c4_bc (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    (C27Q.baseChange (v.adicCompletion ℚ)).c₄ = 0 := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, C27Q_c₄, map_zero]

theorem C27_local_of_val (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℤ)
    (hn : ¬ (12 : ℤ) ∣ n)
    (hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C27Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-n)) (k : ℕ) (hk : 1 ≤ k) :
    (C27Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 := by
  have hm := not_mult_minimal_c4 (v.adicCompletionIntegers ℚ) _ (C27_c4_bc v)
  refine WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_good_minimal_gen _ _ n hn hΔ) hm (fun h => hm h.toHasMultiplicativeReduction) ?_ k hk
  rw [card_residueField_adicCompletionIntegers_rat]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt

theorem C27_LFunction_ppow_of_local (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p)
    (hloc : ∀ k, 1 ≤ k → (C27Q.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0)
    (k : ℕ) (hk : 1 ≤ k) : C27Q.LFunction (p ^ k) = 0 := by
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
      (fun w => w.adicCompletion ℚ) (fun w => C27Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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

theorem C27_LFunction_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (k : ℕ) (hk : 1 ≤ k) :
    C27Q.LFunction (p ^ k) = 0 := by
  rcases hp with rfl | rfl
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp2]; rfl
    exact C27_LFunction_ppow_of_local 2 Nat.prime_two v hp2
      (fun j hj => C27_local_of_val v 4 (by decide) (C27_Δval_two v hv) j hj) k hk
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    have hp3 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp3]; rfl
    exact C27_LFunction_ppow_of_local 3 Nat.prime_three v hp3
      (fun j hj => C27_local_of_val v 9 (by decide) (C27_Δval_three v hv) j hj) k hk

theorem C27_LFunction_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    C27Q.LFunction (p ^ (k + 2)) =
      C27Q.LFunction p * C27Q.LFunction (p ^ (k + 1)) -
        (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * C27Q.LFunction (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb, C27_LFunction_bad p hb (k + 2) (by omega), C27_LFunction_bad p hb (k + 1) (by omega)]; simp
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
    have := WeierstrassCurve.LFunction_rec_of_good C27Q v (C27_good v h2 h3) k
    simpa only [hpv] using this

theorem C27_LFunction_eq (n : ℕ) : C27Q.LFunction n = C36Q.LFunction n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative C27Q)
    (WeierstrassCurve.LFunction_isMultiplicative C36Q)
    (fun p => if p = 2 ∨ p = 3 then 0 else (p : ℤ)) ?_ (fun p hp k => C27_LFunction_rec p hp k)
    (fun p hp k => C36_LFunction_rec C36_LFunction_bad p hp k)
  · rw [h]
  · intro p hp
    haveI := Fact.mk hp
    by_cases hb : p = 2 ∨ p = 3
    · have a := C27_LFunction_bad p hb 1 le_rfl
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
      rw [C27_hprime p hp5, (c36_hprime_ge5 p hp5).trans (c36_prime p hp5), c27_count_eq p hp5]

#print axioms C27_LFunction_eq
