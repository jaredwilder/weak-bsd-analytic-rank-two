import E13Base

open IsDedekindDomain WithZero IsDiscreteValuationRing

set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace E11T

section E11part
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

def E11Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -121, 0⟩

theorem E11Q_Δ : E11Q.Δ = 113379904 := by
  simp [E11Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance E11_isIntegral (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (E11Q.baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -121, 0⟩, by
    ext <;> simp [E11Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;>
      first | rfl | norm_cast | (push_cast; rfl) | simp⟩⟩

theorem E11_good_at (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal)
    (h11 : ((11 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((E11Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hD : ((113379904 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((11 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases v.isPrime.mem_or_mem this with h' | h'
    · exact h2 (v.isPrime.mem_of_pow_mem 6 h')
    · exact h11 (v.isPrime.mem_of_pow_mem 6 h')
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) (E11Q.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E11Q_Δ, map_ofNat]
    have := dvr_val_unit v hD
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

theorem E11_LFunction_rec (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h11 : p ≠ 11) (k : ℕ) :
    E11Q.LFunction (p ^ (k + 2)) =
      E11Q.LFunction p * E11Q.LFunction (p ^ (k + 1)) - (p : ℤ) * E11Q.LFunction (p ^ k) := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have := WeierstrassCurve.LFunction_rec_of_good E11Q v
    (E11_good_at v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (by exact_mod_cast hq 11 (by norm_num) (Ne.symm h11))) k
  simpa only [hpv] using this
end E11part

section E11two
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

theorem E11Q_c₄ : E11Q.c₄ = 5808 := by
  simp [E11Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem E11_vals_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E11Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E11Q.baseChange (v.adicCompletion ℚ)).c₄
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
  have h11 := hu 1771561 (by decide)
  have h711 := hu 363 (by decide)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E11Q_Δ, E11Q_c₄, map_ofNat]
  constructor
  · rw [show (113379904 : v.adicCompletion ℚ) = 2 ^ 6 * ((1771561 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h2, h11, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show (5808 : v.adicCompletion ℚ) = 2 ^ 4 * ((363 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h2, h711, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem E11_localEulerFactor_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (k : ℕ) (hk : 1 ≤ k) :
    (E11Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
  WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_hasGoodReduction_minimal _ _ (E11_vals_at_two v hv).1)
    (not_hasMultiplicativeReduction_minimal _ _ (E11_vals_at_two v hv).1 (E11_vals_at_two v hv).2)
    (fun h => not_hasMultiplicativeReduction_minimal _ _ (E11_vals_at_two v hv).1 (E11_vals_at_two v hv).2
      h.toHasMultiplicativeReduction)
    (by rw [card_residueField_adicCompletionIntegers_rat]; exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt) k hk

theorem E11_LFunction_two_pow (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2) (k : ℕ) (hk : 1 ≤ k) :
    E11Q.LFunction (2 ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · have := E11_localEulerFactor_two v hv k hk
    rwa [hcard v, hp2] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E11Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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

theorem E11_LFunction_ppow_two (k : ℕ) (hk : 1 ≤ k) : E11Q.LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  exact E11_LFunction_two_pow v hv hp2 k hk
end E11two

section E11n11
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
theorem E11_vals_at_n11 (hv : v.asIdeal = Ideal.span {((11 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (h11 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 11 = exp (-1 : ℤ)) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E11Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E11Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-2 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (11 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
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
    E11Q_Δ, E11Q_c₄, map_ofNat]
  constructor
  · rw [show (113379904 : v.adicCompletion ℚ) = 11 ^ 6 * ((64 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h11, h64, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show (5808 : v.adicCompletion ℚ) = 11 ^ 2 * ((48 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h11, h48, mul_one, ← WithZero.exp_nsmul]; norm_num
end E11n11

instance fact_prime_n11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

noncomputable def χ11 : ℕ →* ℤ :=
  (quadraticChar (ZMod 11)).toMonoidHom.comp (Nat.castRingHom (ZMod 11)).toMonoidHom

theorem χ11_sq (p : ℕ) (h11 : p ≠ 11) (hp : p.Prime) : χ11 p * χ11 p = 1 := by
  have hne : ((p : ℕ) : ZMod 11) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact h11 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h).symm
  change quadraticChar (ZMod 11) (p : ZMod 11) * quadraticChar (ZMod 11) (p : ZMod 11) = 1
  rw [← sq]; exact quadraticChar_sq_one hne


section E11n11B
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem dvr_val_n11 (hv : v.asIdeal = Ideal.span {((11 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) 11 = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := 11) (by norm_num) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((11 : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((11 : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((11 : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((11 : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by norm_num) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp
  norm_cast

theorem E11_LFunction_n11_pow (hv : v.asIdeal = Ideal.span {((11 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp11 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 11) (k : ℕ) (hk : 1 ≤ k) :
    E11Q.LFunction (11 ^ k) = 0 := by
  have hvals := E11_vals_at_n11 v hv (dvr_val_n11 v hv)
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hloc : (E11Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
    WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hvals.1)
      (not_mult_minimal_of_c4_two v _ hvals.2)
      (fun h => not_mult_minimal_of_c4_two v _ hvals.2 h.toHasMultiplicativeReduction) (hq v) k hk
  have h11p : Nat.Prime 11 := by norm_num
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 h11p v ?ht k]
  · rwa [hcard v, hp11] at hloc
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E11Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) (by norm_num : 1 < 11)
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 11 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp h11p).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp11.symm)))

theorem E11_LFunction_ppow_n11 (k : ℕ) (hk : 1 ≤ k) : E11Q.LFunction (11 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
    (⟨11, by norm_num⟩ : Nat.Primes)
  have hp11 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 11 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((11 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp11]; rfl
  exact E11_LFunction_n11_pow v hv hp11 k hk
end E11n11B

/-- W2(b) BAD PRIMES, sorry-free: the twist at 2 and 11 for every power. -/
theorem E11_bad_twist_full (p k : ℕ) (hp : p.Prime) (hbad : ¬ (p ≠ 2 ∧ p ≠ 11)) :
    E11Q.LFunction (p ^ k) = χ11 p ^ k * E32Q.LFunction (p ^ k) := by
  have hp121 : p = 2 ∨ p = 11 := by tauto
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(WeierstrassCurve.LFunction_isMultiplicative E11Q).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative E32Q).map_one]
  · rcases hp121 with rfl | rfl
    · rw [E11_LFunction_ppow_two k hk, E32_LFunction_ppow_zero k hk, mul_zero]
    · have h11 : χ11 11 = 0 := by
        change quadraticChar (ZMod 11) ((11 : ℕ) : ZMod 11) = 0
        rw [show ((11 : ℕ) : ZMod 11) = 0 by decide]
        exact MulChar.map_nonunit _ not_isUnit_zero
      rw [E11_LFunction_ppow_n11 k hk, h11, zero_pow (by omega), zero_mul]

/- /solve#2 step 10: E_11's a_p as Mathlib's point count, every p ∤ 10. With E32_ap_formula, E11_ap_twist reduces
to the count identity #Ẽ₅(F_p) - p - 1 = χ₅(p)·(#Ẽ₁(F_p) - p - 1) on the minimal reductions. -/
theorem E11_ap_formula (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h11 : p ≠ 11) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    E11Q.LFunction p = (p : ℤ) + 1 -
      Nat.card (((E11Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have h := WeierstrassCurve.LFunction_apply_prime_of_good E11Q v
    (E11_good_at v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (by exact_mod_cast hq 11 (by norm_num) (Ne.symm h11)))
  rw [hpv] at h
  exact h


section E11redAll
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem E11_red_count_all (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp11 : p ≠ 11) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E11Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-(11 : ZMod p) ^ 2) * xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2n := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h11n := hnot 11 (by norm_num) (Ne.symm hp11)
  have hgood := E11_good_at w h2n h11n
  have hD : ((113379904 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((11 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ w.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases w.isPrime.mem_or_mem this with h' | h'
    · exact h2n (w.isPrime.mem_of_pow_mem 6 h')
    · exact h11n (w.isPrime.mem_of_pow_mem 6 h')
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, ((-121 : ℤ) : R), 0⟩
  have hEq : W'.baseChange K = E11Q.baseChange K := by
    ext <;> simp only [W', E11Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_intCast] <;> simp
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, ((-121 : ℤ) : ZMod p), 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp only [W', E, WeierstrassCurve.map, map_zero, map_intCast]
  have hDp : (113379904 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 6 * 11 ^ 6 : ℕ) : ZMod p) = 0 := by push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.Prime.dvd_mul hpF.out).1 this with h' | h'
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow h'))
    · exact hp11 ((Nat.prime_dvd_prime_iff_eq hpF.out (by norm_num)).1 (hpF.out.dvd_of_dvd_pow h'))
  have hEΔ : E.Δ = 113379904 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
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
  haveI : (((E11Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E11Q_Δ, map_ofNat]
    simpa using dvr_val_unit w hD
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w h2n
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have J := card_point_minimal_reduction_A4 R W' hc1 hc2 hc3 hc6 hW hv2
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((E11Q.baseChange K).minimal R).reduction R).toAffine.Point =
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
end E11redAll

#print axioms E11_red_count_all

/- /solve#2 step 15: W2(b) CLOSE - E_11 = 32a ⊗ χ₅ on every L-coefficient, no sorry in the chain. -/
section W2bFinal
open Finset

theorem E11_count_twist_final (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (p : ℤ) + 1 - Nat.card (((E11Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χ11 p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  haveI hpF : Fact p.Prime := ⟨hp⟩
  intro v
  have h11 := E11_red_count_all p hp2 hp11
  have h1 := E32_red_count_odd p hp2
  simp only at h11 h1
  rw [h11, h1]
  have h11ne : (11 : ZMod p) ≠ 0 := by
    intro h
    have : ((11 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp11 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 this)
  have ht := affine_count_twist p hp2 (11 : ZMod p) h11ne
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
  · have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 11) h1 (by norm_num)
    unfold legendreSym at hrec
    have e1 : (((11 : ℕ) : ℤ) : ZMod p) = (11 : ZMod p) := by push_cast; rfl
    have e2 : (((p : ℕ) : ℤ) : ZMod 11) = ((p : ℕ) : ZMod 11) := by push_cast; rfl
    rw [e1, e2] at hrec
    have hχ : quadraticChar (ZMod p) (11 : ZMod p) = χ11 p := by
      change quadraticChar (ZMod p) (11 : ZMod p) = quadraticChar (ZMod 11) ((p : ℕ) : ZMod 11)
      exact hrec.symm
    rw [← hχ]
    linear_combination -ht
  · have h0 := card_affine_E32 p h3
    rw [← hfil] at ht ⊢
    rw [h0] at ht ⊢
    have : ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-11 ^ 2) * xy.1).card : ℤ) = p := by
      linear_combination ht
    push_cast at this ⊢
    linear_combination -this

theorem E11_ap_twist_final (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h11 : p ≠ 11) :
    E11Q.LFunction p = χ11 p * E32Q.LFunction p := by
  rw [E11_ap_formula p hp h2 h11, E32_ap_formula p hp h2]
  exact E11_count_twist_final p hp h2 h11

/-- **W2(b) CLOSED**: every Dirichlet coefficient of L(E₅) is χ₅ times that of L(32a). -/
theorem E11_coeff_match_final (n : ℕ) (hn : n ≠ 0) : E11Q.LFunction n = χ11 n * E32Q.LFunction n :=
  LFunction_twist E11Q E32Q χ11 (fun p => p ≠ 2 ∧ p ≠ 11) (fun p => (p : ℤ))
    (fun p hp hg => χ11_sq p hg.2 hp)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => E11_LFunction_rec p hp hg.1 hg.2 k)
    (fun p hp hg => E11_ap_twist_final p hp hg.1 hg.2)
    (fun p k hp hb => E11_bad_twist_full p k hp hb) n hn
end W2bFinal

theorem χ11_val (n : ℕ) : χ11 n = quadraticChar (ZMod 11) (n : ZMod 11) := rfl

theorem quadChar11_tri (a : ZMod 11) :
    quadraticChar (ZMod 11) a = 0 ∨ quadraticChar (ZMod 11) a = 1 ∨ quadraticChar (ZMod 11) a = -1 := by
  by_cases h : a = 0
  · left; rw [h, quadraticChar_zero]
  · right; exact quadraticChar_dichotomy h

/-- E_11 COEFFICIENT BOUND: |a_n(E_11)| ≤ n². -/
theorem E11_abs_le_sq (n : ℕ) : |E11Q.LFunction n| ≤ (n : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [E11_coeff_match_final n hn.ne', abs_mul]
  have hχ : |χ11 n| ≤ 1 := by
    rw [χ11_val]
    rcases quadChar11_tri (n : ZMod 11) with h | h | h <;> simp [h]
  have := E32_abs_le_sq n
  calc |χ11 n| * |E32Q.LFunction n| ≤ 1 * |E32Q.LFunction n| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (n : ℤ) ^ 2 := by linarith


end E11T


#print axioms E11T.E11_coeff_match_final
#print axioms E11T.E11_abs_le_sq
