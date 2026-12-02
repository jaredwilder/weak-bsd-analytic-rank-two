import Mathlib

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

open IsDedekindDomain NumberField


theorem card_residueField_adicCompletionIntegers_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let e := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv]
  haveI : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

/-! ## The a_p bridge over ℚ (composition) -/

open IsDedekindDomain NumberField in
theorem WeierstrassCurve.LFunction_apply_prime_of_good (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ)) :
    E.LFunction (Rat.HeightOneSpectrum.primesEquiv v : ℕ) =
      ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) + 1 -
        Nat.card (((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  have hcard := fun w : HeightOneSpectrum (𝓞 ℚ) => card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (𝓞 ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  set p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ) with hp_def
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_prime_single _ ?hf ?h1 hp v ?h0]
  · have := WeierstrassCurve.localEulerFactor_apply_card_of_good (v.adicCompletionIntegers ℚ)
      (E.baseChange (v.adicCompletion ℚ)) hgood (hq v)
    rwa [hcard v] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (𝓞 ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨k, hk⟩
    rw [hcard w] at hk
    have := (Nat.Prime.pow_eq_iff hp).1 hk
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext this.1))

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
open IsDedekindDomain NumberField in
theorem WeierstrassCurve.LFunction_isMultiplicative (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative := by
  have hcard := fun w : HeightOneSpectrum (𝓞 ℚ) => card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (𝓞 ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  apply _root_.isMultiplicative_eulerProduct
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (𝓞 ℚ) => (w.adicCompletionIntegers ℚ))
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
