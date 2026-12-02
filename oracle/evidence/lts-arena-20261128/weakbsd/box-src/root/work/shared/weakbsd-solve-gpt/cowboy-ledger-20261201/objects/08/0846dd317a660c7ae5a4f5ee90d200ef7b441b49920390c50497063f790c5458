import Mathlib
/-! /solve run 5 step 4 (/thinkbigger): THE BRIDGE, every prime at once. For v = (p) in ℤ, the
maximal ideal of adicCompletionIntegers ℚ v is (p). Composes s4k19 (generalised), s5j3, s5t2. -/
open IsDedekindDomain WithZero IsDiscreteValuationRing

theorem irreducible_of_val_exp_neg_one {O : Type*} [CommRing O] [IsDomain O]
    (w : O →* ℤᵐ⁰) (hle : ∀ x, w x ≤ 1) (hunit : ∀ x, IsUnit x ↔ w x = 1)
    {ϖ : O} (h : w ϖ = exp (-1 : ℤ)) : Irreducible ϖ := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := (hunit ϖ).1 hu
    rw [h] at this
    exact absurd (exp_injective (this.trans exp_zero.symm)) (by norm_num)
  · have hm : w a * w b = exp (-1 : ℤ) := by rw [← map_mul, ← hab, h]
    have ha0 : w a ≠ 0 := by intro h0; rw [h0, zero_mul] at hm; exact exp_ne_zero hm.symm
    have hb0 : w b ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact exp_ne_zero hm.symm
    rw [← exp_log ha0, ← exp_log hb0, ← exp_add] at hm
    have hs := exp_injective hm
    have la : log (w a) ≤ 0 := by
      have := hle a; rw [← exp_log ha0, ← exp_zero] at this; exact exp_le_exp.1 this
    have lb : log (w b) ≤ 0 := by
      have := hle b; rw [← exp_log hb0, ← exp_zero] at this; exact exp_le_exp.1 this
    rcases (show log (w a) = 0 ∨ log (w b) = 0 by omega) with h0 | h0
    · left; rw [hunit, ← exp_log ha0, h0, exp_zero]
    · right; rw [hunit, ← exp_log hb0, h0, exp_zero]

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem completion_val_gen {p : ℤ} (hp : p ≠ 0) (hv : v.asIdeal = Ideal.span {(p : NumberField.RingOfIntegers ℚ)}) :
    Valued.v (p : v.adicCompletion ℚ) = exp (-1 : ℤ) := by
  have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) v (p : NumberField.RingOfIntegers ℚ)
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton v (by exact_mod_cast hp) hv] at h
  simpa using h

theorem completion_maximalIdeal_eq {p : ℤ} (hp : p ≠ 0) (hv : v.asIdeal = Ideal.span {(p : NumberField.RingOfIntegers ℚ)}) :
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {(p : v.adicCompletionIntegers ℚ)} := by
  have hI := HeightOneSpectrum.adicCompletionIntegers.integers ℚ v
  let w : v.adicCompletionIntegers ℚ →* ℤᵐ⁰ :=
    { toFun := fun x => Valued.v (x : v.adicCompletion ℚ)
      map_one' := by simp
      map_mul' := by intro x y; simp }
  refine (irreducible_of_val_exp_neg_one w (fun x => hI.2 x)
    (fun x => hI.isUnit_iff_valuation_eq_one) ?_).maximalIdeal_eq
  show Valued.v ((p : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) = _
  simpa using completion_val_gen v hp hv

/-! /solve run 5 step 5 (/jspace): Mathlib's OWN DVR valuation at the 2-adic place: v(2) = exp(-1). -/
theorem dvr_val_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := 2) (by norm_num) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((2 : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((2 : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((2 : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((2 : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by norm_num) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp
  norm_cast

/-! /solve run 5 step 6 (/thinkbigger): the UNIT half at every prime. An integer outside v has
DVR valuation 1 in the completion - 3 at (2), 64 at every odd p. -/
theorem dvr_val_unit {s : ℤ} (hs : (s : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
  have hI := HeightOneSpectrum.adicCompletionIntegers.integers ℚ v
  have hval : Valued.v ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) v (s : NumberField.RingOfIntegers ℚ)
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff.2 hs] at h
    simpa using h
  have hu : IsUnit ((s : ℤ) : v.adicCompletionIntegers ℚ) := by
    rw [hI.isUnit_iff_valuation_eq_one]
    convert hval using 2
    norm_cast
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((s : ℤ) : v.adicCompletionIntegers ℚ)
  rw [HeightOneSpectrum.intValuation_eq_one_iff.2 (by
    intro hm; exact (IsLocalRing.mem_maximalIdeal _).1 hm hu)] at h
  convert h using 2
  norm_cast


/-! /solve run 4 step 17 (/jspace): E32's invariants at 2 in valuation form. For y² = x³ - x,
Δ = 64 = 2⁶ and c₄ = 48 = 2⁴·3. Any valuation with v(2) = exp(-1), v(3) = 1 gives
v(Δ) = exp(-6), v(c₄) = exp(-4): exactly the hypotheses of s4j15 / s4t16. -/

open WithZero

def E32Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

theorem E32Q_Δ : E32Q.Δ = 64 := by
  simp [E32Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem E32Q_c₄ : E32Q.c₄ = 48 := by
  simp [E32Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

theorem vals_of_two {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (h2 : v 2 = exp (-1 : ℤ))
    (h3 : v 3 = 1) : v 64 = exp (-6 : ℤ) ∧ v 48 = exp (-4 : ℤ) := by
  constructor
  · rw [show (64 : K) = 2 ^ 6 by norm_num, map_pow, h2, ← WithZero.exp_nsmul]; norm_num
  · rw [show (48 : K) = 2 ^ 4 * 3 by norm_num, map_mul, map_pow, h2, h3, mul_one,
      ← WithZero.exp_nsmul]; norm_num

section red

/-! /solve run 4 step 15 (/jspace): wire the value-group core into Mathlib's reduction types.
If v(W.Δ) = exp(-6) (E32 at 2: Δ = 64 = 2⁶), NO model C•W has unit discriminant, so Mathlib's minimal
model never has good reduction there. -/

open WithZero IsDedekindDomain IsDiscreteValuationRing

theorem pow12_ne_exp6 (x : ℤᵐ⁰) : x ^ 12 ≠ exp (6 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := (6 : ℤ))).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    simp at this
    omega

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem valuation_Δ_variableChange_ne_one (W : WeierstrassCurve K)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ))
    (C : WeierstrassCurve.VariableChange K) :
    HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ ≠ 1 := by
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hW]
  intro h
  apply pow12_ne_exp6 (HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ))
  have h6 : exp (-6 : ℤ) * exp (6 : ℤ) = (1 : ℤᵐ⁰) := by
    rw [← WithZero.exp_add]; simp
  calc _ = HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ) ^ 12 *
        (exp (-6 : ℤ) * exp (6 : ℤ)) := by rw [h6, mul_one]
    _ = exp (6 : ℤ) := by rw [← mul_assoc, h, one_mul]

theorem not_hasGoodReduction_minimal (W : WeierstrassCurve K)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ)) :
    ¬ (W.minimal R).HasGoodReduction R := by
  intro h
  exact valuation_Δ_variableChange_ne_one R W hW _ h.goodReduction

/-! /solve run 4 step 16 (/thinkbigger): NOT MULTIPLICATIVE. With v(Δ)=exp(-6), v(c₄)=exp(-4):
a unit c₄' = u⁻⁴c₄ forces v(u⁻¹)⁴ = exp 4, so v(Δ') = v(u⁻¹)¹²·exp(-6) = exp 6, never < 1. -/
theorem not_mult_of_vals (W : WeierstrassCurve K)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-4 : ℤ))
    (C : WeierstrassCurve.VariableChange K)
    (hc' : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).c₄ = 1) :
    ¬ HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ < 1 := by
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc] at hc'
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hΔ]
  set x := HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ)
  have hx4 : x ^ 4 = exp (4 : ℤ) := by
    have e : exp (-4 : ℤ) * exp (4 : ℤ) = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
    calc x ^ 4 = x ^ 4 * (exp (-4 : ℤ) * exp (4 : ℤ)) := by rw [e, mul_one]
      _ = (x ^ 4 * exp (-4 : ℤ)) * exp (4 : ℤ) := by rw [mul_assoc]
      _ = exp (4 : ℤ) := by rw [hc', one_mul]
  have hx12 : x ^ 12 = exp (12 : ℤ) := by
    rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, hx4, ← WithZero.exp_nsmul]; norm_num
  rw [hx12, ← WithZero.exp_add]
  norm_num
  rw [← WithZero.exp_zero]
  exact WithZero.exp_le_exp.2 (by norm_num)

theorem not_hasMultiplicativeReduction_minimal (W : WeierstrassCurve K)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-4 : ℤ)) :
    ¬ (W.minimal R).HasMultiplicativeReduction R := by
  intro h
  exact not_mult_of_vals R W hΔ hc _ h.multiplicativeReduction h.badReduction
end red

/-! /solve run 5 step 7 kbk round 1: E32 at the 2-adic place, in Mathlib's own reduction types. -/
theorem E32_vals_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E32Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E32Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-4 : ℤ) := by
  have h3 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
    have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have hv2 := vals_of_two _ (dvr_val_two v hv) h3
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E32Q_Δ, E32Q_c₄, map_ofNat]
  exact hv2

theorem E32_not_good_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    ¬ ((E32Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) :=
  not_hasGoodReduction_minimal _ _ (E32_vals_at_two v hv).1

theorem E32_not_mult_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    ¬ ((E32Q.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ) :=
  not_hasMultiplicativeReduction_minimal _ _ (E32_vals_at_two v hv).1 (E32_vals_at_two v hv).2

section addv

/-! /solve run 4 step 12 (/thinkbigger): the BAD-PRIME branch. Mathlib's localPolynomial is 1 at
additive reduction (neither good nor multiplicative), so the local Euler factor is zero on q^k, k ≥ 1:
a(2^k) = 0 for E32 at 2, the recursion with c = 0. -/

open PowerSeries (invOfUnit constantCoeff)

theorem WeierstrassCurve.localPolynomial_of_additive (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hg : ¬ (W.minimal R).HasGoodReduction R)
    (hm : ¬ (W.minimal R).HasMultiplicativeReduction R)
    (hs : ¬ (W.minimal R).HasSplitMultiplicativeReduction R) :
    W.localPolynomial R = 1 := by
  unfold WeierstrassCurve.localPolynomial
  simp [hg, hm, hs]

theorem WeierstrassCurve.localEulerFactor_ppow_of_additive (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hg : ¬ (W.minimal R).HasGoodReduction R)
    (hm : ¬ (W.minimal R).HasMultiplicativeReduction R)
    (hs : ¬ (W.minimal R).HasSplitMultiplicativeReduction R)
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (k : ℕ) (hk : 1 ≤ k) :
    W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R) ^ k) = 0 := by
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_pow hq,
    WeierstrassCurve.localPolynomial_of_additive R W hg hm hs]
  have : invOfUnit ((1 : Polynomial ℤ) : PowerSeries ℤ) 1 = 1 := by
    rw [Polynomial.coe_one]
    have h := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    simpa using h
  rw [this, PowerSeries.coeff_one, if_neg (by omega)]
end addv

/-! /solve run 5 step 8 (/thinkbigger): E32's LOCAL EULER FACTOR at the 2-adic place vanishes on q^k. -/
theorem E32_localEulerFactor_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hq : 1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) (k : ℕ) (hk : 1 ≤ k) :
    (E32Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
  WeierstrassCurve.localEulerFactor_ppow_of_additive _ _ (E32_not_good_at_two v hv)
    (E32_not_mult_at_two v hv) (fun h => E32_not_mult_at_two v hv h.toHasMultiplicativeReduction)
    hq k hk

theorem card_residueField_adicCompletionIntegers_rat :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let e := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv]
  haveI : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

/-! /solve run 5 step 10 (/thinkbigger): no hypotheses left - E32's local factor at the 2-adic place,
unconditionally, on 𝓞 ℚ. -/
theorem E32_localEulerFactor_two' (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (k : ℕ) (hk : 1 ≤ k) :
    (E32Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
  E32_localEulerFactor_two v hv (by
    rw [card_residueField_adicCompletionIntegers_rat]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt) k hk

section api

/-! # First API for `WeierstrassCurve.LFunction` (Mathlib: AlgebraicGeometry/EllipticCurve/LFunction.lean)
Local Euler factor lemmas: good-reduction polynomial, first coefficient = q + 1 - #W~(k), value 1 at n = 1,
vanishing off powers of q. Consolidated from /solve weakBSD shots k7r1, js9, tb10, imp11. -/

open Polynomial Classical
open PowerSeries (invOfUnit constantCoeff)

namespace WeierstrassCurve

theorem localPolynomial_of_good (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (h : (W.minimal R).HasGoodReduction R) :
    W.localPolynomial R =
      1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1
              - Nat.card ((W.minimal R).reduction R).toAffine.Point) * X
        + C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 := by
  unfold localPolynomial
  simp only [h, if_true]


theorem coeff_one_inv_quad (a q : ℤ) :
    PowerSeries.coeff 1 (invOfUnit ((1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2) 1) = a := by
  set f : PowerSeries ℤ := (1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2 with hf
  have hc : constantCoeff f = ((1 : ℤˣ) : ℤ) := by simp [hf]
  have h := PowerSeries.mul_invOfUnit f 1 hc
  set g := invOfUnit f 1
  have h0 := congrArg (PowerSeries.coeff 0) h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.sum_singleton, Finset.sum_map] at h0 h1
  simp [hf, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow] at h0 h1
  rw [h0, PowerSeries.coeff_mul_X_pow'] at h1
  simp at h1
  linarith

theorem coeff_one_inv_quad_poly (a q : ℤ) :
    PowerSeries.coeff 1 (invOfUnit (((1 : ℤ[X]) - Polynomial.C a * Polynomial.X
      + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) = a := by
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  exact coeff_one_inv_quad a q

theorem localEulerFactor_apply_card_of_good (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (h : (W.minimal R).HasGoodReduction R)
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R)) =
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1
        - Nat.card ((W.minimal R).reduction R).toAffine.Point := by
  unfold localEulerFactor localPowerSeries
  have key := ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq
    (invOfUnit (↑(W.localPolynomial R) : PowerSeries ℤ) 1) 1
  rw [pow_one] at key
  rw [key]
  unfold localPolynomial
  simp only [h, if_true]
  exact coeff_one_inv_quad_poly _ _


theorem localEulerFactor_apply_one (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : W.localEulerFactor R 1 = 1 := by
  unfold localEulerFactor localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_one]
  simp


theorem localEulerFactor_apply_of_not_pow (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (n : ℕ)
    (hn : ¬ ∃ k, Nat.card (IsLocalRing.ResidueField R) ^ k = n) :
    W.localEulerFactor R n = 0 := by
  unfold localEulerFactor
  rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn]
  rfl

end WeierstrassCurve

-- ===== from k14.lean =====

/-! /solve step 13, kbk rapid round 1: global half, finite core.
For arithmetic functions with value 1 at n = 1, the p-th coefficient of a finite product is the
sum of the p-th coefficients (p prime). Feeds the Euler product at p. -/

open ArithmeticFunction

theorem mul_apply_prime_of_one {f g : ArithmeticFunction ℤ} (hf : f 1 = 1) (hg : g 1 = 1)
    {p : ℕ} (hp : p.Prime) : (f * g) p = f p + g p := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b), Nat.Prime.divisors hp,
    Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos, hf, hg]
  ring

theorem prod_apply_one_of_one {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (h1 : ∀ i, f i 1 = 1) : (∏ i ∈ s, f i) 1 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, mul_apply, Nat.divisorsAntidiagonal_one]; simp [h1, ih]

theorem prod_apply_prime_of_one {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (h1 : ∀ i, f i 1 = 1) {p : ℕ} (hp : p.Prime) :
    (∏ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_apply_prime_of_one (h1 a) (prod_apply_one_of_one s f h1) hp,
      ih, Finset.sum_insert ha]

/-- Global step (abstract): if the Euler product is well-behaved and every factor but `i0` vanishes at
the prime `p`, the Euler product's `p`-th coefficient is the `i0` factor's. -/
theorem eulerProduct_apply_prime_single {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ n, ∀ᶠ i in Filter.cofinite, f i n = (1 : ArithmeticFunction ℤ) n)
    (h1 : ∀ i, f i 1 = 1) {p : ℕ} (hp : p.Prime) (i0 : ι) (h0 : ∀ i, i ≠ i0 → f i p = 0) :
    eulerProduct f p = f i0 p := by
  classical
  obtain ⟨s, hs, hsub⟩ := ((tendsTo_eulerProduct_of_tendsTo f hf p).and
    (Filter.eventually_ge_atTop ({i0} : Finset ι))).exists
  rw [← hs, prod_apply_prime_of_one s f h1 hp,
    Finset.sum_eq_single i0 (fun i _ hi => h0 i hi) (fun h => absurd (hsub (Finset.mem_singleton_self i0)) h)]

-- ===== from tb16.lean =====

/-! /solve step 16 (/thinkbigger) shot: the cofinite hypothesis of `tendsTo_eulerProduct_of_tendsTo`
follows from residue sizes going to infinity: if for every n only finitely many factors have q_i <= n,
and every q_i > 1, the family of local factors is cofinitely trivial at every n. -/

namespace WeierstrassCurve
theorem localEulerFactor_apply_of_lt (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (n : ℕ)
    (hn : n < Nat.card (IsLocalRing.ResidueField R)) :
    W.localEulerFactor R n = (1 : ArithmeticFunction ℤ) n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp
    · unfold localEulerFactor localPowerSeries
      rw [ArithmeticFunction.ofPowerSeries_apply_one]; simp
  · have hnp : ¬ ∃ k, Nat.card (IsLocalRing.ResidueField R) ^ k = n := by
      rintro ⟨k, rfl⟩
      rcases k with _ | k
      · simp at h
      · exact absurd hn (not_lt.mpr (Nat.le_self_pow (Nat.succ_ne_zero k) _))
    unfold localEulerFactor
    rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hnp]
    simp [ArithmeticFunction.one_apply, show n ≠ 1 by omega]


theorem cofinite_trivial_of_card_tendsto {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] [∀ i, IsDiscreteValuationRing (R i)] (K : ι → Type*) [∀ i, Field (K i)]
    [∀ i, Algebra (R i) (K i)] [∀ i, IsFractionRing (R i) (K i)] (W : ∀ i, WeierstrassCurve (K i))
    (hq : ∀ i, 1 < Nat.card (IsLocalRing.ResidueField (R i)))
    (hfin : ∀ n : ℕ, {i | Nat.card (IsLocalRing.ResidueField (R i)) ≤ n}.Finite) (n : ℕ) :
    ∀ᶠ i in Filter.cofinite, (W i).localEulerFactor (R i) n = (1 : ArithmeticFunction ℤ) n := by
  refine (hfin n).subset ?_ |> fun h => Filter.eventually_cofinite.mpr h
  intro i hi
  simp only [Set.mem_setOf_eq] at hi ⊢
  by_contra hlt
  exact hi (localEulerFactor_apply_of_lt (R i) (W i) (hq i) n (not_le.mp hlt))

end WeierstrassCurve

-- ===== from tb18.lean =====

/-! /solve step 18 (/thinkbigger) shot at the last wall, over ℚ: the residue field of the completed
integers at v has exactly p = primesEquiv v elements. Route: Mathlib's padicIntEquiv (v-adic integers
≃ ℤ_[p]) carries the residue field; ℤ_[p] has residue field ZMod p. -/

end api

section lift

/-! /solve run 4 step 8 (/thinkbigger): the GLOBAL lift at prime powers. If g is trivial on the
powers of p (g 1 = 1, g(p^j) = 0 for j ≥ 1), then (f * g)(p^k) = f(p^k). Iterated over the Euler
product, only the factor at p survives on powers of p. -/

open ArithmeticFunction

theorem mul_apply_ppow_of_trivial {f g : ArithmeticFunction ℤ} {p : ℕ} (hp : p.Prime)
    (hg1 : g 1 = 1) (hg : ∀ j, 1 ≤ j → g (p ^ j) = 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply, Finset.sum_eq_single (p ^ k, 1)]
  · simp [hg1]
  · rintro ⟨a, b⟩ hab hne
    rw [Nat.mem_divisorsAntidiagonal] at hab
    have hb : b ∣ p ^ k := ⟨a, by rw [← hab.1]; ring⟩
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hb
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exfalso; apply hne; simp at hab; simp [hab.1]
    · simp [hg j hj]
  · intro h; exfalso; apply h
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨by ring, pow_ne_zero _ hp.ne_zero⟩

/-! /solve run 4 step 10 (/thinkbigger): the PRODUCT lift. A finite product of functions trivial on
p-powers is trivial on p-powers; so on p^k a finite Euler product equals its p-factor. -/

theorem prod_trivial_ppow {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ) {p : ℕ}
    (hp : p.Prime) (h1 : ∀ i ∈ s, f i 1 = 1) (ht : ∀ i ∈ s, ∀ j, 1 ≤ j → f i (p ^ j) = 0) :
    (∏ i ∈ s, f i) 1 = 1 ∧ ∀ j, 1 ≤ j → (∏ i ∈ s, f i) (p ^ j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun j hj => by
      simp [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hp.one_lt).ne']⟩
  | insert a s ha ih =>
    obtain ⟨ih1, iht⟩ := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha]
    refine ⟨?_, fun j hj => ?_⟩
    · have := mul_apply_ppow_of_trivial (f := f a) hp ih1 iht 0
      simpa using this.trans (by simpa using h1 a (Finset.mem_insert_self a s))
    · rw [mul_apply_ppow_of_trivial hp ih1 iht j]
      exact ht a (Finset.mem_insert_self a s) j hj

theorem prod_apply_ppow_single {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) {i0 : ι} (hi0 : i0 ∈ s)
    (h1 : ∀ i, f i 1 = 1) (ht : ∀ i, i ≠ i0 → ∀ j, 1 ≤ j → f i (p ^ j) = 0) (k : ℕ) :
    (∏ i ∈ s, f i) (p ^ k) = f i0 (p ^ k) := by
  rw [← Finset.mul_prod_erase s f hi0]
  obtain ⟨t1, tt⟩ := prod_trivial_ppow (s.erase i0) f hp (fun i _ => h1 i)
    (fun i hi => ht i (Finset.ne_of_mem_erase hi))
  exact mul_apply_ppow_of_trivial hp t1 tt k

/-! /solve run 4 step 11 (/impossible): the GLOBAL Euler-product lift at prime powers. -/
theorem eulerProduct_apply_ppow_single {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ n, ∀ᶠ i in Filter.cofinite, f i n = (1 : ArithmeticFunction ℤ) n)
    (h1 : ∀ i, f i 1 = 1) {p : ℕ} (hp : p.Prime) (i0 : ι)
    (ht : ∀ i, i ≠ i0 → ∀ j, 1 ≤ j → f i (p ^ j) = 0) (k : ℕ) :
    eulerProduct f (p ^ k) = f i0 (p ^ k) := by
  classical
  obtain ⟨s, hs, hsub⟩ := ((tendsTo_eulerProduct_of_tendsTo f hf (p ^ k)).and
    (Filter.eventually_ge_atTop ({i0} : Finset ι))).exists
  rw [← hs]
  exact prod_apply_ppow_single s f hp (hsub (Finset.mem_singleton_self i0)) h1 ht k

end lift

/-! /solve run 5 step 11 (/impossible): THE GLOBAL BAD-PRIME COEFFICIENT. a(2^k) = 0 for E32, k ≥ 1,
in Mathlib's own WeierstrassCurve.LFunction. -/
theorem E32_LFunction_two_pow (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2) (k : ℕ) (hk : 1 ≤ k) :
    E32Q.LFunction (2 ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · have := E32_localEulerFactor_two' v hv k hk
    rwa [hcard v, hp2] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E32Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) Nat.one_lt_two
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 2 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp Nat.prime_two).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp2.symm)))


-- ===== tb10s2 =====

/-! /solve run 2, step 1 (/impossible) shot at the next wall: Mathlib's `minimal` is a `choose`, so to
use the a_p bridge on an explicit curve we must know when a given equation is ALREADY minimal.
Rung: an integral equation whose discriminant has valuation 1 is minimal (and so has good reduction). -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

theorem isMinimal_of_valuation_Δ_eq_one (W : WeierstrassCurve K) [hW : IsIntegral R W]
    (hΔ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) : IsMinimal R W := by
  refine ⟨⟨by simpa using hW, fun j _ _ => ?_⟩⟩
  have h1 : valuation_Δ_aux R ((1 : VariableChange K) • W) = ⟨1, le_rfl⟩ := by
    rw [one_smul]; ext; rw [valuation_Δ_aux_eq_of_isIntegral, hΔ]
  show valuation_Δ_aux R (j • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W)
  rw [h1]
  exact (valuation_Δ_aux R (j • W)).2

theorem hasGoodReduction_of_valuation_Δ_eq_one (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    @HasGoodReduction R _ _ _ K _ _ _ W := by
  haveI := isMinimal_of_valuation_Δ_eq_one R W hΔ
  exact ⟨hΔ⟩


/-- Mathlib's chosen minimal model of a curve whose given equation already has unit discriminant
also has unit discriminant: the `choose` cannot pick a worse model. -/
theorem valuation_Δ_minimal_eq_one (W : WeierstrassCurve K) [hW : IsIntegral R W]
    (hΔ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ = 1 := by
  obtain ⟨C, hC⟩ := W.exists_isMinimal R
  have hmin : IsMinimal R (W.minimal R) := inferInstance
  have hint : IsIntegral R (W.minimal R) := inferInstance
  have hle : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ ≤ 1 := by
    have := (valuation_Δ_aux R (W.minimal R)).2
    rwa [valuation_Δ_aux_eq_of_isIntegral] at this
  -- W itself is integral, reachable from W.minimal by the inverse change of variables
  set D := (W.exists_isMinimal R).choose with hD
  have hWm : W.minimal R = D • W := rfl
  have hback : D⁻¹ • W.minimal R = W := by rw [hWm, smul_smul, inv_mul_cancel, one_smul]
  have hge := hmin.val_Δ_maximal.2 (j := D⁻¹) (by show IsIntegral R (D⁻¹ • W.minimal R); rw [hback]; exact hW)
  have h1 : valuation_Δ_aux R ((D⁻¹) • W.minimal R) = ⟨1, le_rfl⟩ := by
    rw [hback]; ext; rw [valuation_Δ_aux_eq_of_isIntegral, hΔ]
  have h2 : valuation_Δ_aux R ((1 : VariableChange K) • W.minimal R) =
      ⟨IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ, hle⟩ := by
    rw [one_smul]; ext; rw [valuation_Δ_aux_eq_of_isIntegral]
  have key : valuation_Δ_aux R ((D⁻¹) • W.minimal R) ≤
      valuation_Δ_aux R ((1 : VariableChange K) • W.minimal R) := by
    by_contra hcon
    push_neg at hcon
    have := hge hcon.le
    exact absurd (lt_of_lt_of_le hcon this) (lt_irrefl _)
  rw [h1, h2] at key
  exact le_antisymm hle (by simpa using key)

end WeierstrassCurve

-- ===== s2r5 =====

/-! /solve run 2 step 5 (/jspace) shot at the last link. If W and C • W both have discriminant valuation 1,
the scaling u of C has valuation 1: u is a unit of R, so C reduces mod the maximal ideal and the
point-count invariance (s2r4) applies to the reductions. Driven by Mathlib's `variableChange_Δ`. -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

theorem valuation_u_eq_one_of_both_unit_disc (W : WeierstrassCurve K) (C : VariableChange K)
    (hW : valuation K (maximalIdeal R) W.Δ = 1)
    (hCW : valuation K (maximalIdeal R) (C • W).Δ = 1) :
    valuation K (maximalIdeal R) (C.u : K) = 1 := by
  rw [variableChange_Δ, map_mul, hW, mul_one, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at hCW
  have h12 : (valuation K (maximalIdeal R) (C.u : K)) ^ 12 = 1 := by
    have := congrArg (·⁻¹) hCW
    simpa [inv_pow] using this
  set v := valuation K (maximalIdeal R) (C.u : K)
  rcases lt_trichotomy v 1 with h | h | h
  · exact absurd h12 (ne_of_lt (pow_lt_one₀ zero_le' h (by norm_num)))
  · exact h
  · exact absurd h12 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
end WeierstrassCurve

-- ===== tb8s2 =====

/-! /solve run 2, step 7 kbk rapid round 1: general integrality of the shift s between two integral models.
If W and C • W are both integral, v(u) = 1 and 2 is a unit (p odd), then v(s) ≤ 1.
Silverman VII.1.3(d), first coordinate, from Mathlib's `variableChange_a₁`. -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

local notation "v" => valuation K (maximalIdeal R)

theorem valuation_a₁_le_one (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₁ ≤ 1 := by
  rw [← integralModel_a₁_eq R W]
  exact valuation_le_one _ _

theorem valuation_s_le_one (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)]
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) : v C.s ≤ 1 := by
  have key : (2 : K) * C.s = (C.u : K) * (C • W).a₁ - W.a₁ := by
    rw [variableChange_a₁]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₁ + 2 * C.s) * this
  have hle : v ((2 : K) * C.s) ≤ 1 := by
    rw [key]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ (valuation_a₁_le_one R W))
    rw [map_mul, hu, one_mul]
    exact valuation_a₁_le_one R (C • W)
  rwa [map_mul, h2, one_mul] at hle


theorem valuation_a₂_le_one (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₂ ≤ 1 := by
  rw [← integralModel_a₂_eq R W]; exact valuation_le_one _ _

theorem valuation_a₃_le_one (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₃ ≤ 1 := by
  rw [← integralModel_a₃_eq R W]; exact valuation_le_one _ _

theorem valuation_r_le_one (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)]
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) : v C.r ≤ 1 := by
  have hs := valuation_s_le_one R W C hu h2
  have key : (3 : K) * C.r = (C.u : K) ^ 2 * (C • W).a₂ - W.a₂ + C.s * W.a₁ + C.s ^ 2 := by
    rw [variableChange_a₂]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * (1 + (C.u : K) * ((C.u⁻¹ : Kˣ) : K)) * this
  have hle : v ((3 : K) * C.r) ≤ 1 := by
    rw [key]
    have hA : v ((C.u : K) ^ 2 * (C • W).a₂) ≤ 1 := by
      rw [map_mul, map_pow, hu, one_pow, one_mul]; exact valuation_a₂_le_one R (C • W)
    have hB : v (W.a₂) ≤ 1 := valuation_a₂_le_one R W
    have hC : v (C.s * W.a₁) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' hs (valuation_a₁_le_one R W)
    have hD : v (C.s ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le' hs
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
      (max_le ((Valuation.map_sub _ _ _).trans (max_le hA hB)) hC)) hD)
  rwa [map_mul, h3, one_mul] at hle

theorem valuation_t_le_one (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)]
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) : v C.t ≤ 1 := by
  have hr := valuation_r_le_one R W C hu h2 h3
  have key : (2 : K) * C.t = (C.u : K) ^ 3 * (C • W).a₃ - W.a₃ - C.r * W.a₁ := by
    rw [variableChange_a₃]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₃ + C.r * W.a₁ + 2 * C.t) *
      (1 + (C.u : K) * ((C.u⁻¹ : Kˣ) : K) + ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 2) * this
  have hle : v ((2 : K) * C.t) ≤ 1 := by
    rw [key]
    have hA : v ((C.u : K) ^ 3 * (C • W).a₃) ≤ 1 := by
      rw [map_mul, map_pow, hu, one_pow, one_mul]; exact valuation_a₃_le_one R (C • W)
    have hC : v (C.r * W.a₁) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' hr (valuation_a₁_le_one R W)
    exact (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le hA (valuation_a₃_le_one R W))) hC)
  rwa [map_mul, h2, one_mul] at hle

end WeierstrassCurve

-- ===== js9s2 =====

/-! /solve run 2 step 9 (/jspace) shot. Anomaly: `integralModel` is a `choose`, but the lift of an integral
curve is UNIQUE because R → K is injective (fraction field). So the choice can never matter, and Mathlib's
`map_variableChange` carries an integral change of variables straight through reduction. -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Any integral lift equals the chosen `integralModel`. -/
theorem integralModel_eq_of_baseChange (W : WeierstrassCurve K) [IsIntegral R W]
    (W' : WeierstrassCurve R) (h : W'⁄K = W) : integralModel R W = W' := by
  have hinj := IsFractionRing.injective R K
  have e := (baseChange_integralModel_eq R W).trans h.symm
  ext <;> apply hinj
  · exact congrArg WeierstrassCurve.a₁ e
  · exact congrArg WeierstrassCurve.a₂ e
  · exact congrArg WeierstrassCurve.a₃ e
  · exact congrArg WeierstrassCurve.a₄ e
  · exact congrArg WeierstrassCurve.a₆ e

/-- An integral change of variables commutes with taking integral models. -/
theorem integralModel_variableChange (W' : WeierstrassCurve R) (C' : VariableChange R)
    [IsIntegral R ((C'.map (algebraMap R K)) • (W'⁄K))] :
    integralModel R ((C'.map (algebraMap R K)) • (W'⁄K)) = C' • W' := by
  apply integralModel_eq_of_baseChange
  exact (map_variableChange W' C' (algebraMap R K)).symm

end WeierstrassCurve

-- ===== s2r2 =====

/-! /solve run 2 step 2 (/thinkbigger) shot: the counting bridge. On an elliptic curve over a finite
field, #Point = #(affine solutions of the equation) + 1 - so `decide` point counts (jspace5) are
exactly the `Nat.card ... Point` that the a_p bridge speaks about. -/

open WeierstrassCurve.Affine

theorem WeierstrassCurve.Affine.card_point_eq_card_equation_add_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    Nat.card W.Point = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := by
  rw [Nat.card_congr W.nonsingularPointEquiv]
  have : {xy : F × F // W.Nonsingular xy.1 xy.2} ≃ {xy : F × F // W.Equation xy.1 xy.2} :=
    Equiv.subtypeEquivRight (fun xy => (W.equation_iff_nonsingular).symm)
  change Nat.card (Option {xy : F × F // W.Nonsingular xy.1 xy.2}) = _
  classical
  rw [Nat.card_congr this.optionCongr, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]

-- ===== s2r4 =====

/-! /solve run 2 step 3 (/jspace) shot. Anomaly: Mathlib's `minimal` is a `choose`, and Mathlib has NO map of
affine points under a change of variables (grep of VariableChange.lean: no `Point`). Build it at the
equation level over a field: (x, y) ↦ (u²x + r, u³y + s u² x + t) sends solutions of C • W to solutions
of W, and back. -/

namespace WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

theorem equation_variableChange_iff (x y : F) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation (C.u ^ 2 * x + C.r)
        (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [Affine.equation_iff, variableChange_def, Units.val_inv_eq_inv_val]
  constructor <;> intro h
  · field_simp at h
    linear_combination h
  · field_simp
    linear_combination h

/-- The affine change of coordinates behind a change of variables, as a bijection of the plane. -/
noncomputable def VariableChange.planeEquiv (C : VariableChange F) : F × F ≃ F × F where
  toFun xy := (C.u ^ 2 * xy.1 + C.r, C.u ^ 3 * xy.2 + C.s * C.u ^ 2 * xy.1 + C.t)
  invFun XY := ((XY.1 - C.r) / C.u ^ 2,
    (XY.2 - C.s * C.u ^ 2 * ((XY.1 - C.r) / C.u ^ 2) - C.t) / C.u ^ 3)
  left_inv xy := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp <;> field_simp <;> ring
  right_inv XY := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp <;> field_simp <;> ring

theorem card_solutions_variableChange :
    Nat.card {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} :=
  Nat.card_congr (Equiv.subtypeEquiv C.planeEquiv
    (fun xy => equation_variableChange_iff W C xy.1 xy.2))

end WeierstrassCurve

section tb14

/-! /solve run 2 step 14 (/thinkbigger) shot: the lifting lemma that packages C as a VariableChange over R.
An element of K with valuation ≤ 1 lifts to R; with valuation exactly 1 it lifts to a unit of R. -/

open IsDedekindDomain IsDiscreteValuationRing

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_lift_of_valuation_le_one (x : K)
    (hx : HeightOneSpectrum.valuation K (maximalIdeal R) x ≤ 1) :
    ∃ r : R, algebraMap R K r = x := by
  exact exists_lift_of_le_one hx

theorem exists_unit_lift_of_valuation_eq_one (x : K)
    (hx : HeightOneSpectrum.valuation K (maximalIdeal R) x = 1) :
    ∃ u : Rˣ, algebraMap R K u = x := by
  obtain ⟨r, hr⟩ := exists_lift_of_valuation_le_one R x hx.le
  have hval : HeightOneSpectrum.valuation K (maximalIdeal R) (algebraMap R K r) = 1 := by rw [hr, hx]
  have hunit : IsUnit r := by
    by_contra hnu
    have hmem : r ∈ (maximalIdeal R).asIdeal := by
      simpa [maximalIdeal] using (IsLocalRing.mem_maximalIdeal r).2 hnu
    have := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) (maximalIdeal R) r).2 hmem
    rw [hval] at this
    exact lt_irrefl _ this
  exact ⟨hunit.unit, by simpa using hr⟩
end tb14

/-! ## The join, step 1: Mathlib's choose'd change of variables to the minimal model is the image of an
INTEGRAL change of variables C' over R (u unit, r s t integral), at residue characteristic >= 5. -/

section JoinLift
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_integral_variableChange (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange K)
    [IsIntegral R (C • W)]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = C := by
  have hu := valuation_u_eq_one_of_both_unit_disc R W C hW hCW
  obtain ⟨u', hu'⟩ := exists_unit_lift_of_valuation_eq_one R (C.u : K) hu
  obtain ⟨r', hr'⟩ := exists_lift_of_valuation_le_one R C.r (valuation_r_le_one R W C hu h2 h3)
  obtain ⟨s', hs'⟩ := exists_lift_of_valuation_le_one R C.s (valuation_s_le_one R W C hu h2)
  obtain ⟨t', ht'⟩ := exists_lift_of_valuation_le_one R C.t (valuation_t_le_one R W C hu h2 h3)
  refine ⟨⟨u', r', s', t'⟩, ?_⟩
  ext
  · simp [VariableChange.map, hu']
  · simp [VariableChange.map, hr']
  · simp [VariableChange.map, hs']
  · simp [VariableChange.map, ht']

end JoinLift

/-! ## The join, step 2: reduction commutes with an integral change of variables. -/

section JoinReduce
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem reduction_variableChange_eq (W' : WeierstrassCurve R) (C' : VariableChange R)
    [IsMinimal R ((C'.map (algebraMap R K)) • (W'⁄K))] :
    ((C'.map (algebraMap R K)) • (W'⁄K)).reduction R =
      (C'.map (IsLocalRing.residue R)) • (W'.map (IsLocalRing.residue R)) := by
  unfold reduction
  rw [integralModel_variableChange]
  exact (map_variableChange W' C' (IsLocalRing.residue R)).symm

end JoinReduce

/-! /solve run 2 step 20 (/thinkbigger): the composition. Any minimal model C•(W'/K) of an integral
curve with unit discriminant reduces to a curve with the SAME number of affine points as W' mod p. -/
section JoinCount
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem card_reduction_minimal_eq (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1) :
    Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        ((C • (W'⁄K)).reduction R).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        (W'.map (IsLocalRing.residue R)).toAffine.Equation xy.1 xy.2} := by
  obtain ⟨C', rfl⟩ := exists_integral_variableChange R (W'⁄K) C hW hCW h2 h3
  rw [reduction_variableChange_eq R W' C']
  exact card_solutions_variableChange _ _

/-! /winner push: the same equality at the level of the Point type the a_p bridge reads. -/
theorem card_point_reduction_minimal_eq (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [((C • (W'⁄K)).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1) :
    Nat.card ((C • (W'⁄K)).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  rw [WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    card_reduction_minimal_eq R W' C hW hCW h2 h3]

/-! The chosen model: Mathlib's own `(W'⁄K).minimal R`, the object inside `E.LFunction`. -/
theorem card_point_minimal_reduction (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    [IsIntegral R ((W'⁄K).minimal R)]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [(((W'⁄K).minimal R).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1) :
    Nat.card (((W'⁄K).minimal R).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  haveI hI : IsIntegral R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    ‹IsIntegral R ((W'⁄K).minimal R)›
  haveI hM : IsMinimal R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    (exists_isMinimal R (W'⁄K)).choose_spec
  haveI hE : (((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)).reduction R).IsElliptic :=
    ‹(((W'⁄K).minimal R).reduction R).IsElliptic›
  exact card_point_reduction_minimal_eq R W' (exists_isMinimal R (W'⁄K)).choose hW
    (valuation_Δ_minimal_eq_one R (W'⁄K) hW) h2 h3
end JoinCount

/-! /solve run 5 step 12 (/thinkbigger): GOOD REDUCTION AT EVERY ODD PLACE, one theorem. -/
instance E32_isIntegral :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (E32Q.baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -1, 0⟩, by
    ext <;> simp [E32Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩⟩

theorem E32_good_at_odd (hv : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((E32Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have h64 : ((64 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h
    apply hv
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
    exact v.isPrime.mem_of_pow_mem 6 this
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) (E32Q.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E32Q_Δ, map_ofNat]
    have := dvr_val_unit v h64
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

section rec

/-! /solve run 4 step 7 kbk round 1: the LOCAL recursion. The power series inverse of
1 - aT + qT² has coefficients c with c(k+2) = a c(k+1) - q c(k). Pushed through ofPowerSeries this is
the prime-power recursion of E.LFunction at a good prime. -/

open PowerSeries (invOfUnit constantCoeff)

theorem coeff_inv_quad_rec (a q : ℤ) (k : ℕ) :
    let g := invOfUnit ((1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2) 1
    PowerSeries.coeff (k + 2) g = a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro g
  set f : PowerSeries ℤ := (1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2 with hf
  have hc : constantCoeff f = ((1 : ℤˣ) : ℤ) := by simp [hf]
  have h := PowerSeries.mul_invOfUnit f 1 hc
  have hexp : f * g = g - PowerSeries.C a * (PowerSeries.X * g)
      + PowerSeries.C q * (PowerSeries.X ^ 2 * g) := by rw [hf]; ring
  have hk := congrArg (PowerSeries.coeff (k + 2)) h
  rw [hexp] at hk
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one] at hk
  rw [show k + 2 = (k + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_X_pow_mul'] at hk
  simp at hk
  linarith
end rec

/-! /solve run 5 step 13 kbk round 1: the GOOD-PLACE local recursion, any curve, any DVR. -/
theorem WeierstrassCurve.localEulerFactor_rec_of_good (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (h : (W.minimal R).HasGoodReduction R)
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (k : ℕ) :
    let q := Nat.card (IsLocalRing.ResidueField R)
    let a : ℤ := (q : ℤ) + 1 - Nat.card ((W.minimal R).reduction R).toAffine.Point
    W.localEulerFactor R (q ^ (k + 2)) =
      a * W.localEulerFactor R (q ^ (k + 1)) - (q : ℤ) * W.localEulerFactor R (q ^ k) := by
  intro q a
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq,
    ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq,
    ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq]
  rw [WeierstrassCurve.localPolynomial_of_good R W h]
  have key := coeff_inv_quad_rec a (q : ℤ) k
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  exact key

/-! /solve run 5 step 14 (/thinkbigger): EVERY curve over ℚ, EVERY place: the global coefficient at
p^n IS the local Euler factor at that place. -/
theorem WeierstrassCurve.LFunction_ppow_eq_local (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℕ) :
    E.LFunction ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) ^ n) =
      (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
        (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ n) := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hp := (Rat.HeightOneSpectrum.primesEquiv v).2
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht n, hcard v]
  · intro m
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E.baseChange (w.adicCompletion ℚ)) hq ?_ m
    intro m'
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m'}.Finite :=
      ((Set.finite_Iic m').preimage (Subtype.val_injective.injOn))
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
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣
        (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h2))

/-- THE GLOBAL HECKE RECURSION at every good prime, every elliptic curve over ℚ. -/
theorem WeierstrassCurve.LFunction_rec_of_good (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ)) (k : ℕ) :
    let p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
    E.LFunction (p ^ (k + 2)) = E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k) := by
  intro p
  have h1 := WeierstrassCurve.LFunction_ppow_eq_local E v 1
  rw [pow_one] at h1
  rw [WeierstrassCurve.LFunction_ppow_eq_local, WeierstrassCurve.LFunction_ppow_eq_local,
    WeierstrassCurve.LFunction_ppow_eq_local, h1, pow_one]
  have hq : 1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := by
    rw [card_residueField_adicCompletionIntegers_rat]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt
  have hp : (p : ℤ) = (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℤ) := by
    rw [card_residueField_adicCompletionIntegers_rat]
  rw [hp, WeierstrassCurve.localEulerFactor_apply_card_of_good _ _ hgood hq]
  exact WeierstrassCurve.localEulerFactor_rec_of_good _ _ hgood hq k

section place
/-! /solve run 5 step 15 (/jspace): PRIME -> PLACE. For a place v of NumberField.RingOfIntegers ℚ with primesEquiv v = p:
v.asIdeal = (p), and an integer n is in v iff p ∣ n. Removes every ideal hypothesis from the E32 chain. -/
open IsDedekindDomain

theorem place_asIdeal_eq (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    v.asIdeal = Ideal.span {(((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) : NumberField.RingOfIntegers ℚ)} := by
  set e := Rat.IsIntegralClosure.intEquiv (NumberField.RingOfIntegers ℚ)
  have h := Rat.HeightOneSpectrum.span_natGenerator v
  have h2 : v.asIdeal = (v.asIdeal.map e).map e.symm := by
    first
      | (rw [Ideal.map_symm]; exact (Ideal.comap_map_of_bijective _ e.bijective).symm)
      | (ext x; simp [Ideal.mem_map_of_equiv])
      | (ext x; constructor
         · intro hx; exact Ideal.mem_map_of_mem _ (by simpa using Ideal.mem_map_of_mem (e : NumberField.RingOfIntegers ℚ →+* ℤ) hx)
         · intro hx; simpa using hx)
  rw [h2, ← h, Ideal.map_span, Set.image_singleton]
  congr 2
  rw [RingEquiv.symm_apply_eq]
  simp
  rfl

theorem int_mem_place_iff (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℤ) :
    (n : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal ↔ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ n := by
  rw [place_asIdeal_eq, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have := congrArg Rat.ringOfIntegersEquiv hc
    simp only [map_mul, map_intCast] at this
    exact ⟨_, this⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by push_cast; ring⟩
end place

/-! /solve run 5 step 16 (/thinkbigger): E32's side of wall (A), EVERY PRIME. -/
theorem E32_LFunction_ppow_zero (k : ℕ) (hk : 1 ≤ k) : E32Q.LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  exact E32_LFunction_two_pow v hv hp2 k hk

theorem E32_LFunction_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    E32Q.LFunction (p ^ (k + 2)) =
      E32Q.LFunction p * E32Q.LFunction (p ^ (k + 1)) - (if p = 2 then 0 else (p : ℤ)) * E32Q.LFunction (p ^ k) := by
  by_cases h2 : p = 2
  · subst h2
    have a := E32_LFunction_ppow_zero (k + 2) (by omega)
    have b := E32_LFunction_ppow_zero (k + 1) (by omega)
    rw [a, b]; simp
  · rw [if_neg h2]
    set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hodd : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      rw [int_mem_place_iff, hpv]
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast hd)
      exact h2 this
    have := WeierstrassCurve.LFunction_rec_of_good E32Q v (E32_good_at_odd v hodd) k
    simpa only [hpv] using this

section mult
open ArithmeticFunction
theorem isMultiplicative_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ i, (f i).IsMultiplicative) : (∏ i ∈ s, f i).IsMultiplicative := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultiplicative_one
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact (hf a).mul ih

theorem isMultiplicative_eulerProduct {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ n, ∀ᶠ i in Filter.cofinite, f i n = (1 : ArithmeticFunction ℤ) n)
    (hm : ∀ i, (f i).IsMultiplicative) : (eulerProduct f).IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · obtain ⟨s, hs⟩ := (tendsTo_eulerProduct_of_tendsTo f hf 1).exists
    rw [← hs]; exact (isMultiplicative_finset_prod s f hm).map_one
  · obtain ⟨s, h1, h2, h3⟩ := ((tendsTo_eulerProduct_of_tendsTo f hf (m * n)).and
      ((tendsTo_eulerProduct_of_tendsTo f hf m).and (tendsTo_eulerProduct_of_tendsTo f hf n))).exists
    rw [← h1, ← h2, ← h3]
    exact (isMultiplicative_finset_prod s f hm).map_mul_of_coprime hmn

theorem isMultiplicative_of_primePow_support {f : ArithmeticFunction ℤ} {p : ℕ} (hp : p.Prime)
    (h1 : f 1 = 1) (hs : ∀ n, f n ≠ 0 → ∃ k, n = p ^ k) : f.IsMultiplicative := by
  refine ⟨h1, fun {m n} hmn => ?_⟩
  rcases eq_or_ne m 1 with rfl | hm1
  · simp [h1]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [h1]
  -- neither is 1: both sides vanish
  have key : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 1 → b ≠ 1 → f a ≠ 0 → f b = 0 := by
    intro a b hab ha hb hfa
    by_contra hfb
    obtain ⟨i, rfl⟩ := hs a hfa
    obtain ⟨j, rfl⟩ := hs b hfb
    have hi : i ≠ 0 := by rintro rfl; simp at ha
    have hj : j ≠ 0 := by rintro rfl; simp at hb
    have := (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hi) _ _).1 hab
    have := (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hj) _ _).1 this
    exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)
  have hprod : f m * f n = 0 := by
    by_cases hfm : f m = 0
    · simp [hfm]
    · simp [key m n hmn hm1 hn1 hfm]
  rw [hprod]
  by_contra hmn0
  obtain ⟨k, hk⟩ := hs (m * n) hmn0
  have hmd : m ∣ p ^ k := hk ▸ dvd_mul_right m n
  have hnd : n ∣ p ^ k := hk ▸ dvd_mul_left n m
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hmd
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hnd
  have ha : a ≠ 0 := by rintro rfl; simp at hm1
  have hb : b ≠ 0 := by rintro rfl; simp at hn1
  have := (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero ha) _ _).1 hmn
  have := (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hb) _ _).1 this
  exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)

/-! /solve run 4 step 5 (/jspace): the ASSEMBLY. Mathlib's L-function of every elliptic curve
over ℚ is a multiplicative arithmetic function. -/
open IsDedekindDomain in
theorem WeierstrassCurve.LFunction_isMultiplicative (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  apply _root_.isMultiplicative_eulerProduct
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    have hp : (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))).Prime := by
      rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2
    refine isMultiplicative_of_primePow_support hp
      (WeierstrassCurve.localEulerFactor_apply_one _ _) (fun n hn => ?_)
    by_contra hne
    exact hn (WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w) n
      (fun ⟨k, hk⟩ => hne ⟨k, hk.symm⟩))

#print axioms WeierstrassCurve.LFunction_isMultiplicative
end mult
section recur
open ArithmeticFunction

theorem ppow_eq_of_recursion {f g : ArithmeticFunction ℤ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) {p : ℕ} (c : ℤ) (h1 : f p = g p)
    (rf : ∀ k, f (p ^ (k + 2)) = f p * f (p ^ (k + 1)) - c * f (p ^ k))
    (rg : ∀ k, g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - c * g (p ^ k)) :
    ∀ k, f (p ^ k) = g (p ^ k) := by
  have key : ∀ k, f (p ^ k) = g (p ^ k) ∧ f (p ^ (k + 1)) = g (p ^ (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨by simp [hf.map_one, hg.map_one], by simpa using h1⟩
    | succ k ih => exact ⟨ih.2, by rw [rf, rg, ih.1, ih.2, h1]⟩
  exact fun k => (key k).1

theorem eq_of_recursion {f g : ArithmeticFunction ℤ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) (c : ℕ → ℤ) (h1 : ∀ p, p.Prime → f p = g p)
    (rf : ∀ p, p.Prime → ∀ k, f (p ^ (k + 2)) = f p * f (p ^ (k + 1)) - c p * f (p ^ k))
    (rg : ∀ p, p.Prime → ∀ k, g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - c p * g (p ^ k)) :
    f = g :=
  (hf.eq_iff_eq_on_prime_powers f g hg).2 fun p k hp =>
    ppow_eq_of_recursion hf hg (c p) (h1 p hp) (rf p hp) (rg p hp) k
end recur

/-! /solve run 5 step 17 (/jspace): WALL (A) ASSEMBLY. Everything about E32 is discharged; what is left
is exactly three facts about the Hecke series hc (the race lane). -/
theorem E32_wallA (hc : ArithmeticFunction ℤ) (hm : hc.IsMultiplicative)
    (hprime : ∀ p, p.Prime → E32Q.LFunction p = hc p)
    (hrec : ∀ p, p.Prime → ∀ k, hc (p ^ (k + 2)) =
      hc p * hc (p ^ (k + 1)) - (if p = 2 then 0 else (p : ℤ)) * hc (p ^ k)) :
    ∀ n, E32Q.LFunction n = hc n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative E32Q) hm
    (fun p => if p = 2 then 0 else (p : ℤ)) hprime (fun p hp k => E32_LFunction_rec p hp k) hrec
  intro n; rw [h]
