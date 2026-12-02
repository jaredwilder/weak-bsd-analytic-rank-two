import E13Base

open IsDedekindDomain WithZero IsDiscreteValuationRing

set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace FearlessPrimeCoeff

section EnPart
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

def EnQ (n : ℕ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩

theorem EnQ_Δ (n : ℕ) : (EnQ n).Δ = ((64 * (n : ℤ) ^ 6 : ℤ) : ℚ) := by
  simp [EnQ, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem EnQ_c₄ (n : ℕ) : (EnQ n).c₄ = ((48 * (n : ℤ) ^ 2 : ℤ) : ℚ) := by
  simp [EnQ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring

instance En_isIntegral (n : ℕ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) ((EnQ n).baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, ((-((n : ℤ) ^ 2) : ℤ) : v.adicCompletionIntegers ℚ), 0⟩, by
    ext <;> simp [EnQ, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩⟩

theorem En_D_notin (n : ℕ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal)
    (hn : ((n : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((64 * (n : ℤ) ^ 6 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
  intro h
  have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((n : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal := by
    have e : ((64 * (n : ℤ) ^ 6 : ℤ) : NumberField.RingOfIntegers ℚ) =
        ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((n : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 := by
      push_cast; ring
    rwa [e] at h
  rcases v.isPrime.mem_or_mem this with h' | h'
  · exact h2 (v.isPrime.mem_of_pow_mem 6 h')
  · exact hn (v.isPrime.mem_of_pow_mem 6 h')

theorem En_good_at (n : ℕ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal)
    (hn : ((n : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    (((EnQ n).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hD := En_D_notin n v h2 hn
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, EnQ_Δ, map_intCast]
    exact dvr_val_unit v hD
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

theorem En_LFunction_rec (n : ℕ) (hn : n.Prime) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hpn : p ≠ n) (k : ℕ) :
    (EnQ n).LFunction (p ^ (k + 2)) =
      (EnQ n).LFunction p * (EnQ n).LFunction (p ^ (k + 1)) - (p : ℤ) * (EnQ n).LFunction (p ^ k) := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have := WeierstrassCurve.LFunction_rec_of_good (EnQ n) v
    (En_good_at n v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (hq n hn (Ne.symm hpn))) k
  simpa only [hpv] using this
end EnPart

theorem int_not_two_dvd_of_odd {x : ℤ} (hx : Odd x) : ¬ (2 : ℤ) ∣ x :=
  fun h => (Int.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr h)

section EnTwo
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem En_vals_at_two (n : ℕ) (hodd : n % 2 = 1)
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).c₄
          = exp (-4 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (2 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have ho : Odd (n : ℤ) := Int.odd_iff.mpr (by omega)
  have h2 := dvr_val_two v hv
  have hA := hu ((n : ℤ) ^ 6) (int_not_two_dvd_of_odd (ho.pow))
  have hB := hu (3 * (n : ℤ) ^ 2) (int_not_two_dvd_of_odd ((by decide : Odd (3 : ℤ)).mul ho.pow))
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    EnQ_Δ, EnQ_c₄, map_intCast]
  constructor
  · rw [show ((64 * (n : ℤ) ^ 6 : ℤ) : v.adicCompletion ℚ) = 2 ^ 6 * (((n : ℤ) ^ 6 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, h2, hA, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show ((48 * (n : ℤ) ^ 2 : ℤ) : v.adicCompletion ℚ) = 2 ^ 4 * ((3 * (n : ℤ) ^ 2 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, h2, hB, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem En_LFunction_ppow_two (n : ℕ) (hodd : n % 2 = 1) (k : ℕ) (hk : 1 ≤ k) : (EnQ n).LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  have hvals := En_vals_at_two v n hodd hv
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hloc : ((EnQ n).baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
    WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hvals.1)
      (not_hasMultiplicativeReduction_minimal _ _ hvals.1 hvals.2)
      (fun h => not_hasMultiplicativeReduction_minimal _ _ hvals.1 hvals.2 h.toHasMultiplicativeReduction)
      (hq v) k hk
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · rwa [hcard v, hp2] at hloc
  · intro m
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => (EnQ n).baseChange (w.adicCompletion ℚ)) hq ?_ m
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
end EnTwo

section EnAtN
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem dvr_val_gen (n : ℕ) (hn0 : (n : ℤ) ≠ 0)
    (hv : v.asIdeal = Ideal.span {((n : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) ((n : ℤ) : v.adicCompletion ℚ) = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := (n : ℤ)) hn0 hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((n : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((n : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((n : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((n : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v hn0 hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp

theorem En_vals_at_n (n : ℕ) (hn : n.Prime) (h8 : n % 4 = 1)
    (hv : v.asIdeal = Ideal.span {((n : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).c₄
          = exp (-2 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (n : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have hnge := hn.two_le
  have hn2 : ¬ n ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hn3 : ¬ n ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h64 := hu 64 (by
    intro h
    have h' : n ∣ 2 ^ 6 := by exact_mod_cast h
    exact hn2 (hn.dvd_of_dvd_pow h'))
  have h48 := hu 48 (by
    intro h
    have h' : n ∣ 2 ^ 4 * 3 := by exact_mod_cast h
    rcases (Nat.Prime.dvd_mul hn).1 h' with h'' | h''
    · exact hn2 (hn.dvd_of_dvd_pow h'')
    · exact hn3 h'')
  have hnv := dvr_val_gen v n (by exact_mod_cast hn.ne_zero) hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    EnQ_Δ, EnQ_c₄, map_intCast]
  constructor
  · rw [show ((64 * (n : ℤ) ^ 6 : ℤ) : v.adicCompletion ℚ) = ((n : ℤ) : v.adicCompletion ℚ) ^ 6 * ((64 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, hnv, h64, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show ((48 * (n : ℤ) ^ 2 : ℤ) : v.adicCompletion ℚ) = ((n : ℤ) : v.adicCompletion ℚ) ^ 2 * ((48 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, hnv, h48, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem En_LFunction_ppow_n (n : ℕ) (hn : n.Prime) (h8 : n % 4 = 1) (k : ℕ) (hk : 1 ≤ k) :
    (EnQ n).LFunction (n ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
    (⟨n, hn⟩ : Nat.Primes)
  have hpn : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = n := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((n : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hpn]
  have hvals := En_vals_at_n v n hn h8 hv
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hloc : ((EnQ n).baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
    WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hvals.1)
      (not_mult_minimal_of_c4_two v _ hvals.2)
      (fun h => not_mult_minimal_of_c4_two v _ hvals.2 h.toHasMultiplicativeReduction) (hq v) k hk
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hn v ?ht k]
  · rwa [hcard v, hpn] at hloc
  · intro m
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => (EnQ n).baseChange (w.adicCompletion ℚ)) hq ?_ m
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hn.one_lt
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ n ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp hn).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hpn.symm)))
end EnAtN

/-- the quadratic character mod the prime n: m ↦ (m / n), 0 when n ∣ m. -/
noncomputable def χn (n : ℕ) [Fact n.Prime] : ℕ →* ℤ :=
  (quadraticChar (ZMod n)).toMonoidHom.comp (Nat.castRingHom (ZMod n)).toMonoidHom

theorem χn_eq_jacobiSym (n : ℕ) [hF : Fact n.Prime] (m : ℕ) : χn n m = jacobiSym (m : ℤ) n := by
  rw [← jacobiSym.legendreSym.to_jacobiSym n (m : ℤ)]
  change quadraticChar (ZMod n) ((m : ℕ) : ZMod n) = quadraticChar (ZMod n) (((m : ℕ) : ℤ) : ZMod n)
  push_cast; rfl

theorem χn_sq (n : ℕ) [hF : Fact n.Prime] (p : ℕ) (hpn : p ≠ n) (hp : p.Prime) : χn n p * χn n p = 1 := by
  have hne : ((p : ℕ) : ZMod n) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hpn ((Nat.prime_dvd_prime_iff_eq hF.out hp).1 h).symm
  change quadraticChar (ZMod n) (p : ZMod n) * quadraticChar (ZMod n) (p : ZMod n) = 1
  rw [← sq]; exact quadraticChar_sq_one hne

theorem En_bad_twist_full (n : ℕ) [hF : Fact n.Prime] (h8 : n % 4 = 1) (p k : ℕ) (hp : p.Prime)
    (hbad : ¬ (p ≠ 2 ∧ p ≠ n)) :
    (EnQ n).LFunction (p ^ k) = χn n p ^ k * E32Q.LFunction (p ^ k) := by
  have hp2n : p = 2 ∨ p = n := by tauto
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(WeierstrassCurve.LFunction_isMultiplicative (EnQ n)).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative E32Q).map_one]
  · rcases hp2n with rfl | hpe
    · rw [En_LFunction_ppow_two n (by omega) k hk, E32_LFunction_ppow_zero k hk, mul_zero]
    · rw [hpe]
      have hz : χn n n = 0 := by
        change quadraticChar (ZMod n) ((n : ℕ) : ZMod n) = 0
        rw [ZMod.natCast_self]
        exact MulChar.map_nonunit _ not_isUnit_zero
      rw [En_LFunction_ppow_n n hF.out h8 k hk, hz, zero_pow (by omega), zero_mul]

theorem En_ap_formula (n : ℕ) (hn : n.Prime) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hpn : p ≠ n) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (EnQ n).LFunction p = (p : ℤ) + 1 -
      Nat.card ((((EnQ n).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have h := WeierstrassCurve.LFunction_apply_prime_of_good (EnQ n) v
    (En_good_at n v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (hq n hn (Ne.symm hpn)))
  rw [hpv] at h
  exact h

theorem chin_reciprocity (n : ℕ) [hF : Fact n.Prime] (h8 : n % 4 = 1) (p : ℕ) [hpF : Fact p.Prime]
    (hp2 : p ≠ 2) (hpn : p ≠ n) :
    quadraticChar (ZMod p) ((n : ℕ) : ZMod p) = χn n p := by
  have h := legendreSym.quadratic_reciprocity_one_mod_four (p := n) (q := p) (by omega) hp2
  unfold legendreSym at h
  change quadraticChar (ZMod p) ((n : ℕ) : ZMod p) = quadraticChar (ZMod n) ((p : ℕ) : ZMod n)
  have e1 : (((n : ℕ) : ℤ) : ZMod p) = ((n : ℕ) : ZMod p) := by push_cast; rfl
  have e2 : (((p : ℕ) : ℤ) : ZMod n) = ((p : ℕ) : ZMod n) := by push_cast; rfl
  rw [e1, e2] at h
  exact h

theorem zmod_natCast_prime_ne_zero (p : ℕ) [hpF : Fact p.Prime] (q : ℕ) (hq : q.Prime) (hqp : q ≠ p) :
    ((q : ℕ) : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 h).symm

section EnRedAll
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem En_red_count_all (n : ℕ) (hn : n.Prime) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hpn : p ≠ n) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card ((((EnQ n).baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + (-((n : ℕ) : ZMod p) ^ 2) * xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2n := hnot 2 Nat.prime_two (Ne.symm hp2)
  have hnn := hnot n hn (Ne.symm hpn)
  have hgood := En_good_at n w (by exact_mod_cast h2n) hnn
  have hD := En_D_notin n w (by exact_mod_cast h2n) hnn
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, ((-((n : ℤ) ^ 2) : ℤ) : R), 0⟩
  have hEq : W'.baseChange K = (EnQ n).baseChange K := by
    ext <;> simp [W', EnQ, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, ((-((n : ℤ) ^ 2) : ℤ) : ZMod p), 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp only [W', E, WeierstrassCurve.map, map_zero, map_intCast]
  have h2z := zmod_natCast_prime_ne_zero p 2 Nat.prime_two (Ne.symm hp2)
  have hnz := zmod_natCast_prime_ne_zero p n hn (Ne.symm hpn)
  have hDp : (64 * ((n : ℕ) : ZMod p) ^ 6 : ZMod p) ≠ 0 := by
    rw [show (64 : ZMod p) = ((2 : ℕ) : ZMod p) ^ 6 by push_cast; norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2z) (pow_ne_zero _ hnz)
  have hEΔ : E.Δ = 64 * ((n : ℕ) : ZMod p) ^ 6 := by
    simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit hDp)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact hDp this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : ((((EnQ n).baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, EnQ_Δ, map_intCast]
    exact dvr_val_unit w hD
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w h2n
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have J := card_point_minimal_reduction_A4 R W' hc1 hc2 hc3 hc6 hW hv2
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card ((((EnQ n).baseChange K).minimal R).reduction R).toAffine.Point =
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
end EnRedAll

section EnFinal
open Finset

theorem En_count_twist_final (n : ℕ) [hF : Fact n.Prime] (h8 : n % 4 = 1) (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpn : p ≠ n) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (p : ℤ) + 1 - Nat.card ((((EnQ n).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χn n p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  haveI hpF : Fact p.Prime := ⟨hp⟩
  intro v
  have hn' := En_red_count_all n hF.out p hp2 hpn
  have h1 := E32_red_count_odd p hp2
  simp only at hn' h1
  rw [hn', h1]
  have hnz := zmod_natCast_prime_ne_zero p n hF.out (Ne.symm hpn)
  have ht := affine_count_twist p hp2 ((n : ℕ) : ZMod p) hnz
  rw [← chin_reciprocity n h8 p hp2 hpn]
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  rw [hfil]
  push_cast
  linear_combination -ht

theorem En_ap_twist_final (n : ℕ) [hF : Fact n.Prime] (h8 : n % 4 = 1) (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (hpn : p ≠ n) :
    (EnQ n).LFunction p = χn n p * E32Q.LFunction p := by
  rw [En_ap_formula n hF.out p hp h2 hpn, E32_ap_formula p hp h2]
  exact En_count_twist_final n h8 p hp h2 hpn

theorem En_coeff_match_chi (n : ℕ) [hF : Fact n.Prime] (h8 : n % 4 = 1) (m : ℕ) (hm : m ≠ 0) :
    (EnQ n).LFunction m = χn n m * E32Q.LFunction m :=
  LFunction_twist (EnQ n) E32Q (χn n) (fun p => p ≠ 2 ∧ p ≠ n) (fun p => (p : ℤ))
    (fun p hp hg => χn_sq n p hg.2 hp)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => En_LFunction_rec n hF.out p hp hg.1 hg.2 k)
    (fun p hp hg => En_ap_twist_final n h8 p hp hg.1 hg.2)
    (fun p k hp hb => En_bad_twist_full n h8 p k hp hb) m hm
end EnFinal

/-- **GENERAL E_n COEFFICIENT TWIST**: for every prime n ≡ 5 mod 8, every Dirichlet coefficient of
L(y² = x³ - n²x) is the Jacobi symbol (m/n) times that of L(32a) (E32Q : y² = x³ - x). -/
theorem En_coeff_match (n : ℕ) (hn : n.Prime) (h8 : n % 4 = 1) (m : ℕ) (hm : m ≠ 0) :
    (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction m =
      jacobiSym (m : ℤ) n * E32Q.LFunction m := by
  haveI : Fact n.Prime := ⟨hn⟩
  rw [← χn_eq_jacobiSym n m]
  exact En_coeff_match_chi n h8 m hm

end FearlessPrimeCoeff

#print axioms FearlessPrimeCoeff.En_coeff_match
#print axioms FearlessPrimeCoeff.En_coeff_match_chi
