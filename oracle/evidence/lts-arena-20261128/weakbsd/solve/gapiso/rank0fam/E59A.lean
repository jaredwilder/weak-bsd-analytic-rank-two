import E13Base

open IsDedekindDomain WithZero IsDiscreteValuationRing

set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace E59T

section E59part
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

def E59Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -3481, 0⟩

theorem E59Q_Δ : E59Q.Δ = 2699554153024 := by
  simp [E59Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance E59_isIntegral (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (E59Q.baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -3481, 0⟩, by
    ext <;> simp [E59Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;>
      first | rfl | norm_cast | (push_cast; rfl) | simp⟩⟩

theorem E59_good_at (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal)
    (h59 : ((59 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((E59Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hD : ((2699554153024 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((59 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases v.isPrime.mem_or_mem this with h' | h'
    · exact h2 (v.isPrime.mem_of_pow_mem 6 h')
    · exact h59 (v.isPrime.mem_of_pow_mem 6 h')
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) (E59Q.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E59Q_Δ, map_ofNat]
    have := dvr_val_unit v hD
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

theorem E59_LFunction_rec (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h59 : p ≠ 59) (k : ℕ) :
    E59Q.LFunction (p ^ (k + 2)) =
      E59Q.LFunction p * E59Q.LFunction (p ^ (k + 1)) - (p : ℤ) * E59Q.LFunction (p ^ k) := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have := WeierstrassCurve.LFunction_rec_of_good E59Q v
    (E59_good_at v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (by exact_mod_cast hq 59 (by norm_num) (Ne.symm h59))) k
  simpa only [hpv] using this
end E59part

section E59two
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

theorem E59Q_c₄ : E59Q.c₄ = 167088 := by
  simp [E59Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem E59_vals_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E59Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E59Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-4 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (2 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have h2 := dvr_val_two v hv
  have h59 := hu 42180533641 (by decide)
  have h759 := hu 10443 (by decide)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E59Q_Δ, E59Q_c₄, map_ofNat]
  constructor
  · rw [show (2699554153024 : v.adicCompletion ℚ) = 2 ^ 6 * ((42180533641 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h2, h59, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show (167088 : v.adicCompletion ℚ) = 2 ^ 4 * ((10443 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h2, h759, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem E59_localEulerFactor_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (k : ℕ) (hk : 1 ≤ k) :
    (E59Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
  WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_hasGoodReduction_minimal _ _ (E59_vals_at_two v hv).1)
    (not_hasMultiplicativeReduction_minimal _ _ (E59_vals_at_two v hv).1 (E59_vals_at_two v hv).2)
    (fun h => not_hasMultiplicativeReduction_minimal _ _ (E59_vals_at_two v hv).1 (E59_vals_at_two v hv).2
      h.toHasMultiplicativeReduction)
    (by rw [card_residueField_adicCompletionIntegers_rat]; exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt) k hk

theorem E59_LFunction_two_pow (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2) (k : ℕ) (hk : 1 ≤ k) :
    E59Q.LFunction (2 ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · have := E59_localEulerFactor_two v hv k hk
    rwa [hcard v, hp2] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E59Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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

theorem E59_LFunction_ppow_two (k : ℕ) (hk : 1 ≤ k) : E59Q.LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  exact E59_LFunction_two_pow v hv hp2 k hk
end E59two

section E59n59
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
theorem E59_vals_at_n59 (hv : v.asIdeal = Ideal.span {((59 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (h59 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 59 = exp (-1 : ℤ)) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E59Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E59Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-2 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (59 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have h64 := hu 64 (by decide)
  have h48 := hu 48 (by decide)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E59Q_Δ, E59Q_c₄, map_ofNat]
  constructor
  · rw [show (2699554153024 : v.adicCompletion ℚ) = 59 ^ 6 * ((64 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h59, h64, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show (167088 : v.adicCompletion ℚ) = 59 ^ 2 * ((48 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h59, h48, mul_one, ← WithZero.exp_nsmul]; norm_num
end E59n59

instance fact_prime_n59 : Fact (Nat.Prime 59) := ⟨by norm_num⟩

noncomputable def χ59 : ℕ →* ℤ :=
  (quadraticChar (ZMod 59)).toMonoidHom.comp (Nat.castRingHom (ZMod 59)).toMonoidHom

theorem χ59_sq (p : ℕ) (h59 : p ≠ 59) (hp : p.Prime) : χ59 p * χ59 p = 1 := by
  have hne : ((p : ℕ) : ZMod 59) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact h59 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h).symm
  change quadraticChar (ZMod 59) (p : ZMod 59) * quadraticChar (ZMod 59) (p : ZMod 59) = 1
  rw [← sq]; exact quadraticChar_sq_one hne


section E59n59B
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem dvr_val_n59 (hv : v.asIdeal = Ideal.span {((59 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) 59 = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := 59) (by norm_num) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((59 : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((59 : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((59 : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((59 : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by norm_num) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp
  norm_cast

theorem E59_LFunction_n59_pow (hv : v.asIdeal = Ideal.span {((59 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp59 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 59) (k : ℕ) (hk : 1 ≤ k) :
    E59Q.LFunction (59 ^ k) = 0 := by
  have hvals := E59_vals_at_n59 v hv (dvr_val_n59 v hv)
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hloc : (E59Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
    WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hvals.1)
      (not_mult_minimal_of_c4_two v _ hvals.2)
      (fun h => not_mult_minimal_of_c4_two v _ hvals.2 h.toHasMultiplicativeReduction) (hq v) k hk
  have h59p : Nat.Prime 59 := by norm_num
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 h59p v ?ht k]
  · rwa [hcard v, hp59] at hloc
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E59Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) (by norm_num : 1 < 59)
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 59 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp h59p).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp59.symm)))

theorem E59_LFunction_ppow_n59 (k : ℕ) (hk : 1 ≤ k) : E59Q.LFunction (59 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
    (⟨59, by norm_num⟩ : Nat.Primes)
  have hp59 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 59 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((59 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp59]; rfl
  exact E59_LFunction_n59_pow v hv hp59 k hk
end E59n59B

/-- W2(b) BAD PRIMES, sorry-free: the twist at 2 and 59 for every power. -/
theorem E59_bad_twist_full (p k : ℕ) (hp : p.Prime) (hbad : ¬ (p ≠ 2 ∧ p ≠ 59)) :
    E59Q.LFunction (p ^ k) = χ59 p ^ k * E32Q.LFunction (p ^ k) := by
  have hp3481 : p = 2 ∨ p = 59 := by tauto
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(WeierstrassCurve.LFunction_isMultiplicative E59Q).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative E32Q).map_one]
  · rcases hp3481 with rfl | rfl
    · rw [E59_LFunction_ppow_two k hk, E32_LFunction_ppow_zero k hk, mul_zero]
    · have h59 : χ59 59 = 0 := by
        change quadraticChar (ZMod 59) ((59 : ℕ) : ZMod 59) = 0
        rw [show ((59 : ℕ) : ZMod 59) = 0 by decide]
        exact MulChar.map_nonunit _ not_isUnit_zero
      rw [E59_LFunction_ppow_n59 k hk, h59, zero_pow (by omega), zero_mul]

/- /solve#2 step 10: E_59's a_p as Mathlib's point count, every p ∤ 10. With E32_ap_formula, E59_ap_twist reduces
to the count identity #Ẽ₅(F_p) - p - 1 = χ₅(p)·(#Ẽ₁(F_p) - p - 1) on the minimal reductions. -/
theorem E59_ap_formula (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h59 : p ≠ 59) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    E59Q.LFunction p = (p : ℤ) + 1 -
      Nat.card (((E59Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have h := WeierstrassCurve.LFunction_apply_prime_of_good E59Q v
    (E59_good_at v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (by exact_mod_cast hq 59 (by norm_num) (Ne.symm h59)))
  rw [hpv] at h
  exact h


section E59redAll
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem E59_red_count_all (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp59 : p ≠ 59) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E59Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-(59 : ZMod p) ^ 2) * xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2n := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h59n := hnot 59 (by norm_num) (Ne.symm hp59)
  have hgood := E59_good_at w h2n h59n
  have hD : ((2699554153024 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((59 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ w.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases w.isPrime.mem_or_mem this with h' | h'
    · exact h2n (w.isPrime.mem_of_pow_mem 6 h')
    · exact h59n (w.isPrime.mem_of_pow_mem 6 h')
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, ((-3481 : ℤ) : R), 0⟩
  have hEq : W'.baseChange K = E59Q.baseChange K := by
    ext <;> simp only [W', E59Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_intCast] <;> simp
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, ((-3481 : ℤ) : ZMod p), 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp only [W', E, WeierstrassCurve.map, map_zero, map_intCast]
  have hDp : (2699554153024 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 6 * 59 ^ 6 : ℕ) : ZMod p) = 0 := by push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.Prime.dvd_mul hpF.out).1 this with h' | h'
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow h'))
    · exact hp59 ((Nat.prime_dvd_prime_iff_eq hpF.out (by norm_num)).1 (hpF.out.dvd_of_dvd_pow h'))
  have hEΔ : E.Δ = 2699554153024 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit hDp)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact hDp this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((E59Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E59Q_Δ, map_ofNat]
    simpa using dvr_val_unit w hD
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w h2n
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have J := card_point_minimal_reduction_A4 R W' hc1 hc2 hc3 hc6 hW hv2
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((E59Q.baseChange K).minimal R).reduction R).toAffine.Point =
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
  constructor <;> intro h <;> linear_combination h
end E59redAll

#print axioms E59_red_count_all

/- /solve#2 step 15: W2(b) CLOSE - E_59 = 32a ⊗ χ₅ on every L-coefficient, no sorry in the chain. -/
section W2bFinal
open Finset

theorem E59_count_twist_final (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp59 : p ≠ 59) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (p : ℤ) + 1 - Nat.card (((E59Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χ59 p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  haveI hpF : Fact p.Prime := ⟨hp⟩
  intro v
  have h59 := E59_red_count_all p hp2 hp59
  have h1 := E32_red_count_odd p hp2
  simp only at h59 h1
  rw [h59, h1]
  have h59ne : (59 : ZMod p) ≠ 0 := by
    intro h
    have : ((59 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp59 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 this)
  have ht := affine_count_twist p hp2 (59 : ZMod p) h59ne
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  rw [hfil]
  push_cast
  have hodd : p % 4 = 1 ∨ p % 4 = 3 := by
    have := hp.eq_one_or_self_of_dvd 2
    rcases Nat.even_or_odd p with he | ho
    · exact absurd ((Nat.Prime.even_iff hp).1 he) hp2
    · omega
  rcases hodd with h1 | h3
  · have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 59) h1 (by norm_num)
    unfold legendreSym at hrec
    have e1 : (((59 : ℕ) : ℤ) : ZMod p) = (59 : ZMod p) := by push_cast; rfl
    have e2 : (((p : ℕ) : ℤ) : ZMod 59) = ((p : ℕ) : ZMod 59) := by push_cast; rfl
    rw [e1, e2] at hrec
    have hχ : quadraticChar (ZMod p) (59 : ZMod p) = χ59 p := by
      change quadraticChar (ZMod p) (59 : ZMod p) = quadraticChar (ZMod 59) ((p : ℕ) : ZMod 59)
      exact hrec.symm
    rw [← hχ]
    linear_combination -ht
  · have h0 := card_affine_E32 p h3
    rw [← hfil] at ht ⊢
    rw [h0] at ht ⊢
    have : ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-59 ^ 2) * xy.1).card : ℤ) = p := by
      linear_combination ht
    push_cast at this ⊢
    linear_combination -this

theorem E59_ap_twist_final (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h59 : p ≠ 59) :
    E59Q.LFunction p = χ59 p * E32Q.LFunction p := by
  rw [E59_ap_formula p hp h2 h59, E32_ap_formula p hp h2]
  exact E59_count_twist_final p hp h2 h59

/-- **W2(b) CLOSED**: every Dirichlet coefficient of L(E₅) is χ₅ times that of L(32a). -/
theorem E59_coeff_match_final (n : ℕ) (hn : n ≠ 0) : E59Q.LFunction n = χ59 n * E32Q.LFunction n :=
  LFunction_twist E59Q E32Q χ59 (fun p => p ≠ 2 ∧ p ≠ 59) (fun p => (p : ℤ))
    (fun p hp hg => χ59_sq p hg.2 hp)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => E59_LFunction_rec p hp hg.1 hg.2 k)
    (fun p hp hg => E59_ap_twist_final p hp hg.1 hg.2)
    (fun p k hp hb => E59_bad_twist_full p k hp hb) n hn
end W2bFinal

theorem χ59_val (n : ℕ) : χ59 n = quadraticChar (ZMod 59) (n : ZMod 59) := rfl

theorem quadChar59_tri (a : ZMod 59) :
    quadraticChar (ZMod 59) a = 0 ∨ quadraticChar (ZMod 59) a = 1 ∨ quadraticChar (ZMod 59) a = -1 := by
  by_cases h : a = 0
  · left; rw [h, quadraticChar_zero]
  · right; exact quadraticChar_dichotomy h

/-- E_59 COEFFICIENT BOUND: |a_n(E_59)| ≤ n². -/
theorem E59_abs_le_sq (n : ℕ) : |E59Q.LFunction n| ≤ (n : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [E59_coeff_match_final n hn.ne', abs_mul]
  have hχ : |χ59 n| ≤ 1 := by
    rw [χ59_val]
    rcases quadChar59_tri (n : ZMod 59) with h | h | h <;> simp [h]
  have := E32_abs_le_sq n
  calc |χ59 n| * |E32Q.LFunction n| ≤ 1 * |E32Q.LFunction n| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (n : ℤ) ^ 2 := by linarith


end E59T


#print axioms E59T.E59_coeff_match_final
#print axioms E59T.E59_abs_le_sq
