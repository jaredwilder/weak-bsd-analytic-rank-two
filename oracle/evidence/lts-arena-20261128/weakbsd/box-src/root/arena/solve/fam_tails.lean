
/- /solve#2 step 16 (/thinkbigger): THE FAMILY. The minimal-model count bridge for EVERY congruent curve
E_n : y² = x³ - n²x at every place where 64n⁶ is a unit (p = 3 included), one theorem for all n. -/
def EnQ (n : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, ((-(n ^ 2) : ℤ) : ℚ), 0⟩

theorem EnQ_Δ (n : ℤ) : (EnQ n).Δ = ((64 * n ^ 6 : ℤ) : ℚ) := by
  simp [EnQ, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

section EnRed
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem En_red_count (n : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2)
    (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hw : w = (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩)
    [IsIntegral (w.adicCompletionIntegers ℚ) ((EnQ n).baseChange (w.adicCompletion ℚ))]
    (hgood : (((EnQ n).baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ))
    (hD : ((64 * n ^ 6 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    Nat.card ((((EnQ n).baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + ((-(n ^ 2) : ℤ) : ZMod p) * xy.1).card + 1 := by
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p := by
    subst hw; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h2n : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro hd
    rw [int_mem_place_iff, hpv] at hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (by exact_mod_cast hd))
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, ((-(n ^ 2) : ℤ) : R), 0⟩
  have hEq : W'.baseChange K = (EnQ n).baseChange K := by
    ext <;> simp only [W', EnQ, WeierstrassCurve.baseChange, WeierstrassCurve.map, _root_.map_zero, map_intCast] <;> simp
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, ((-(n ^ 2) : ℤ) : ZMod p), 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp only [W', E, WeierstrassCurve.map, _root_.map_zero, map_intCast]
  haveI : (((EnQ n).baseChange K).minimal R).reduction R |>.IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, EnQ_Δ, map_intCast]
    exact dvr_val_unit w hD
  -- residue curve elliptic: its Δ maps to the image of 64n⁶, a unit
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    have hΔR : W'.Δ = ((64 * n ^ 6 : ℤ) : R) := by
      simp [W', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    have hu : IsUnit W'.Δ := by
      have h1 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
          (algebraMap R K W'.Δ) = 1 := by
        rw [← WeierstrassCurve.map_Δ]; exact hW
      obtain ⟨u, hu⟩ := exists_unit_lift_of_valuation_eq_one R _ h1
      rw [← IsFractionRing.injective R K hu]; exact u.isUnit
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 ?_
    rw [WeierstrassCurve.map_Δ]; exact hu.map _
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w h2n
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have J := card_point_minimal_reduction_A4 R W' hc1 hc2 hc3 hc6 hW hv2
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic :=
    inferInstance
  haveI hEell : E.IsElliptic := by rw [← hmapE]; exact hmapell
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
  all_goals (constructor <;> intro h <;> linear_combination h)
end EnRed

#print axioms En_red_count

/- /solve#2 step 17 (/jspace): THE FAMILY, good reduction + integrality + Hecke recursion + the
UNCONDITIONAL count bridge for every E_n : y² = x³ - n²x at every p ∤ 2n. -/
section EnGood
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

instance En_isIntegral (n : ℤ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) ((EnQ n).baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, ((-(n ^ 2) : ℤ) : v.adicCompletionIntegers ℚ), 0⟩, by
    ext <;> simp only [EnQ, WeierstrassCurve.baseChange, WeierstrassCurve.map, _root_.map_zero, map_intCast] <;>
      first | rfl | norm_cast | (push_cast; rfl) | simp⟩⟩

theorem En_good_at (n : ℤ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hD : ((64 * n ^ 6 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    (((EnQ n).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, EnQ_Δ, map_intCast]
    exact dvr_val_unit v hD
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

/-- 64n⁶ is a unit at p exactly when p ∤ 2n. -/
theorem En_disc_not_mem (n : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    ((64 * n ^ 6 : ℤ) : NumberField.RingOfIntegers ℚ) ∉
      ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩).asIdeal := by
  set w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  intro hd
  rw [int_mem_place_iff, hpv] at hd
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpF.out
  rcases hpz.dvd_or_dvd hd with h | h
  · have : (p : ℤ) ∣ 2 ^ 6 := by norm_num; exact h
    have h2 := hpz.dvd_of_dvd_pow this
    have : p ∣ 2 := by exact_mod_cast h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 this)
  · exact hpn (hpz.dvd_of_dvd_pow h)

/-- **THE FAMILY COUNT BRIDGE, UNCONDITIONAL**: every E_n, every prime p ∤ 2n. -/
theorem En_red_count_all (n : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card ((((EnQ n).baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + ((-(n ^ 2) : ℤ) : ZMod p) * xy.1).card + 1 := by
  intro w
  have hD := En_disc_not_mem n p hp2 hpn
  exact En_red_count n p hp2 w rfl (En_good_at n w hD) hD
end EnGood

#print axioms En_red_count_all

/- /solve#2 step 17: THE FAMILY TWIST at every good prime, for EVERY n (general theorem, real proof):
a_p(E_n) = (n/p)·a_p(32a) on Mathlib's minimal reductions, p ∤ 2n. -/
section EnTwist
open Finset

theorem En_count_twist (n : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    (p : ℤ) + 1 - Nat.card ((((EnQ n).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point =
      quadraticChar (ZMod p) (n : ZMod p) *
        ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  intro v
  have h5 := En_red_count_all n p hp2 hpn
  have h1 := E32_red_count_odd p hp2
  simp only at h5 h1
  rw [h5, h1]
  have hne : (n : ZMod p) ≠ 0 := by
    intro h
    exact hpn ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 h)
  have ht := affine_count_twist p hp2 (n : ZMod p) hne
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  have hfil2 : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + ((-(n ^ 2) : ℤ) : ZMod p) * xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-(n : ZMod p) ^ 2) * xy.1) := by
    apply Finset.filter_congr; intro xy _; push_cast; constructor <;> intro h <;> linear_combination h
  rw [hfil, hfil2]
  push_cast
  linear_combination -ht

/-- **THE FAMILY COEFFICIENT MATCH**: any χ agreeing with (n/p) at good primes and with the
bad-prime factors gives L(E_n) = χ·L(32a). Remaining per-n inputs: reciprocity (hχ) and bad primes (hbad). -/
theorem En_coeff_match (n : ℤ) (χ : ℕ →* ℤ)
    (hχ : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ (p : ℤ) ∣ n →
      χ p = quadraticChar (ZMod p) (n : ZMod p))
    (hrecn : ∀ (p k : ℕ), p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ n →
      (EnQ n).LFunction (p ^ (k + 2)) =
        (EnQ n).LFunction p * (EnQ n).LFunction (p ^ (k + 1)) - (p : ℤ) * (EnQ n).LFunction (p ^ k))
    (hapn : ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → ¬ (p : ℤ) ∣ n →
      let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
      (EnQ n).LFunction p = (p : ℤ) + 1 - Nat.card ((((EnQ n).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point)
    (hbad : ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ n) →
      (EnQ n).LFunction (p ^ k) = χ p ^ k * E32Q.LFunction (p ^ k))
    (m : ℕ) (hm : m ≠ 0) : (EnQ n).LFunction m = χ m * E32Q.LFunction m :=
  LFunction_twist (EnQ n) E32Q χ (fun p => p ≠ 2 ∧ ¬ (p : ℤ) ∣ n) (fun p => (p : ℤ))
    (fun p hp hg => by
      haveI : Fact p.Prime := ⟨hp⟩
      rw [hχ p hg.1 hg.2, ← sq]
      have hne : (n : ZMod p) ≠ 0 := fun h => hg.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 h)
      exact quadraticChar_sq_one hne)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => hrecn p k hp hg.1 hg.2)
    (fun p hp hg => by
      haveI : Fact p.Prime := ⟨hp⟩
      rw [hapn p hp hg.1 hg.2, E32_ap_formula p hp hg.1, hχ p hg.1 hg.2]
      exact En_count_twist n p hg.1 hg.2)
    hbad m hm
end EnTwist

#print axioms En_count_twist
#print axioms En_coeff_match

/- /solve#2 step 18 (/thinkbigger): discharge the Hecke recursion and a_p formula for EVERY E_n,
so the family coefficient match carries only reciprocity + bad primes. -/
section EnLF
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem En_place_facts (n : ℤ) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p ∧
    (((EnQ n).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro v
  exact ⟨congrArg Subtype.val (Equiv.apply_symm_apply _ _), En_good_at n v (En_disc_not_mem n p h2 hpn)⟩

theorem En_LFunction_rec (n : ℤ) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) (k : ℕ) :
    (EnQ n).LFunction (p ^ (k + 2)) =
      (EnQ n).LFunction p * (EnQ n).LFunction (p ^ (k + 1)) - (p : ℤ) * (EnQ n).LFunction (p ^ k) := by
  obtain ⟨hpv, hg⟩ := En_place_facts n p hp h2 hpn
  have := WeierstrassCurve.LFunction_rec_of_good (EnQ n) _ hg k
  rw [hpv] at this
  exact this

theorem En_ap_formula (n : ℤ) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (EnQ n).LFunction p = (p : ℤ) + 1 - Nat.card ((((EnQ n).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  obtain ⟨hpv, hg⟩ := En_place_facts n p hp h2 hpn
  have h := WeierstrassCurve.LFunction_apply_prime_of_good (EnQ n) v hg
  rw [hpv] at h
  exact h

/-- **FAMILY COEFFICIENT MATCH v2**: only reciprocity (hχ) and bad primes (hbad) remain per n. -/
theorem En_coeff_match_v2 (n : ℤ) (χ : ℕ →* ℤ)
    (hχ : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ (p : ℤ) ∣ n →
      χ p = quadraticChar (ZMod p) (n : ZMod p))
    (hbad : ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ n) →
      (EnQ n).LFunction (p ^ k) = χ p ^ k * E32Q.LFunction (p ^ k))
    (m : ℕ) (hm : m ≠ 0) : (EnQ n).LFunction m = χ m * E32Q.LFunction m :=
  En_coeff_match n χ hχ (fun p k hp h2 hpn => En_LFunction_rec n p hp h2 hpn k)
    (fun p hp h2 hpn => En_ap_formula n p hp h2 hpn) hbad m hm
end EnLF

#print axioms En_coeff_match_v2

/- /solve#2 step 19 kbk r1: hχ for the WHOLE n ≡ 1 mod 4 family. χ_n(m) = J(m | n) as a monoid hom,
and (n/p) = χ_n(p) at every odd prime p by Jacobi reciprocity. -/
def χJ (n : ℕ) : ℕ →* ℤ where
  toFun m := jacobiSym m n
  map_one' := by simp [jacobiSym.one_left]
  map_mul' a b := by push_cast; exact jacobiSym.mul_left a b n

theorem chiJ_reciprocity (n : ℕ) (hn4 : n % 4 = 1) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) :
    χJ n p = quadraticChar (ZMod p) (((n : ℤ) : ZMod p)) := by
  have hodd : Odd p := hpF.out.odd_of_ne_two hp2
  have h := jacobiSym.quadratic_reciprocity_one_mod_four hn4 hodd
  change jacobiSym (p : ℤ) n = _
  rw [← h, ← jacobiSym.legendreSym.to_jacobiSym]
  rfl

/-- The family coefficient match with reciprocity DISCHARGED: only the bad primes remain. -/
theorem En_coeff_match_J (n : ℕ) (hn4 : n % 4 = 1)
    (hbad : ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ (n : ℤ)) →
      (EnQ n).LFunction (p ^ k) = χJ n p ^ k * E32Q.LFunction (p ^ k))
    (m : ℕ) (hm : m ≠ 0) : (EnQ n).LFunction m = χJ n m * E32Q.LFunction m :=
  En_coeff_match_v2 (n : ℤ) (χJ n) (fun p _ hp2 _ => chiJ_reciprocity n hn4 p hp2) hbad m hm

#print axioms En_coeff_match_J

/- /solve#2 step 20: En_bad_primes REDUCED to the additive-reduction vanishing of E_n's own coefficients.
The χ side (χ_n(p) = 0 for p | n) and the 32a side at 2 are proved. -/

/-- GAP A: E_n's Dirichlet coefficients vanish at every prime power above p | n (additive reduction). -/
theorem En_LFunction_bad_odd (n : ℕ) (p k : ℕ) (hp : p.Prime) (hpn : (p : ℤ) ∣ (n : ℤ)) (hk : 1 ≤ k) :
    (EnQ n).LFunction (p ^ k) = 0 := by
  sorry

/-- GAP B: E_n's Dirichlet coefficients vanish at 2^k (additive reduction at 2, Δ = 64n⁶). -/
theorem En_LFunction_bad_two (n : ℕ) (k : ℕ) (hk : 1 ≤ k) : (EnQ n).LFunction (2 ^ k) = 0 := by
  sorry

theorem chiJ_bad (n p : ℕ) (hn0 : n ≠ 0) (hp : p.Prime) (hpn : (p : ℤ) ∣ (n : ℤ)) : χJ n p = 0 := by
  haveI : NeZero n := ⟨hn0⟩
  change jacobiSym (p : ℤ) n = 0
  rw [jacobiSym.eq_zero_iff_not_coprime]
  intro hc
  have h := Int.dvd_coe_gcd (dvd_refl (p : ℤ)) hpn
  rw [hc] at h
  have : p ∣ 1 := by exact_mod_cast h
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem En_bad_primes (n : ℕ) (hn4 : n % 4 = 1) :
    ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ (n : ℤ)) →
      (EnQ n).LFunction (p ^ k) = χJ n p ^ k * E32Q.LFunction (p ^ k) := by
  intro p k hp hbad
  rcases k with _ | k
  · simp only [pow_zero]
    rw [(WeierstrassCurve.LFunction_isMultiplicative _).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative _).map_one, one_mul]
  · by_cases h2 : p = 2
    · subst h2
      rw [En_LFunction_bad_two n (k + 1) (by omega), E32_LFunction_ppow_zero (k + 1) (by omega), mul_zero]
    · have hpn : (p : ℤ) ∣ (n : ℤ) := by tauto
      rw [En_LFunction_bad_odd n p (k + 1) hp hpn (by omega), chiJ_bad n p (by omega) hp hpn, zero_pow (by omega), zero_mul]

/-- THE FAMILY CLOSE (coefficient side): L(E_n) = χ_n · L(32a) for every n ≡ 1 mod 4. OPEN only at GAP A/B. -/
theorem En_family_coeff (n : ℕ) (hn4 : n % 4 = 1) (m : ℕ) (hm : m ≠ 0) :
    (EnQ n).LFunction m = χJ n m * E32Q.LFunction m :=
  En_coeff_match_J n hn4 (En_bad_primes n hn4) m hm

#print axioms chiJ_bad
#print axioms En_family_coeff

/- /solve#2 step 21 (/winner): GAP B CLOSED for every odd n. E_n is additive at 2:
v₂(Δ) = v₂(64n⁶) = 6, v₂(c₄) = v₂(48n²) = 4, so L(E_n) vanishes at 2^k, k ≥ 1. -/
section EnTwo
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

theorem EnQ_c₄ (n : ℤ) : (EnQ n).c₄ = ((48 * n ^ 2 : ℤ) : ℚ) := by
  simp [EnQ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem En_vals_at_two (n : ℤ) (hn : ¬ (2 : ℤ) ∣ n)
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
  have hp2 : Prime (2 : ℤ) := Int.prime_two
  have h2 := dvr_val_two v hv
  have h6 := hu (n ^ 6) (fun h => hn (hp2.dvd_of_dvd_pow h))
  have h3 := hu (3 * n ^ 2) (fun h => by
    rcases hp2.dvd_or_dvd h with h' | h'
    · exact absurd h' (by decide)
    · exact hn (hp2.dvd_of_dvd_pow h'))
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    EnQ_Δ, EnQ_c₄, map_intCast]
  constructor
  · rw [show ((64 * n ^ 6 : ℤ) : v.adicCompletion ℚ) = 2 ^ 6 * ((n ^ 6 : ℤ) : v.adicCompletion ℚ) by
      push_cast; ring, map_mul, map_pow, h2, h6, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show ((48 * n ^ 2 : ℤ) : v.adicCompletion ℚ) = 2 ^ 4 * ((3 * n ^ 2 : ℤ) : v.adicCompletion ℚ) by
      push_cast; ring, map_mul, map_pow, h2, h3, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem En_LFunction_two_pow (n : ℤ) (hn : ¬ (2 : ℤ) ∣ n)
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2) (k : ℕ) (hk : 1 ≤ k) :
    (EnQ n).LFunction (2 ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hval := En_vals_at_two v n hn hv
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · have := WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hval.1)
      (not_hasMultiplicativeReduction_minimal _ _ hval.1 hval.2)
      (fun h => not_hasMultiplicativeReduction_minimal _ _ hval.1 hval.2 h.toHasMultiplicativeReduction)
      (hq v) k hk
    rwa [hcard v, hp2] at this
  · intro m
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => (EnQ n).baseChange (w.adicCompletion ℚ)) hq ?_ m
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) Nat.one_lt_two
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 2 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp Nat.prime_two).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp2.symm)))
end EnTwo

theorem En_LFunction_ppow_two (n : ℤ) (hn : ¬ (2 : ℤ) ∣ n) (k : ℕ) (hk : 1 ≤ k) :
    (EnQ n).LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  exact En_LFunction_two_pow v n hn hv hp2 k hk

#print axioms En_LFunction_ppow_two

/- /solve#3 step 2 (/thinkbigger): GAP A for the family. At a prime p ∥ n with p ∤ 6, E_n is additive:
v_p(Δ) = v_p(64n⁶) = 6 and v_p(c₄) = v_p(48n²) = 2, so L(E_n) vanishes at p^k, k ≥ 1. -/
section EnOdd
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem dvr_val_prime (p : ℕ) (hp : p.Prime)
    (hv : v.asIdeal = Ideal.span {((p : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) (p : v.adicCompletion ℚ)
        = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := p) (by exact_mod_cast hp.ne_zero) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((p : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((p : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, _root_.map_zero] at h1
    rw [show (((p : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((p : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by exact_mod_cast hp.ne_zero) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp

theorem En_vals_at_odd (p : ℕ) (hp : p.Prime) (n m : ℤ) (hnm : n = p * m) (hm : ¬ (p : ℤ) ∣ m)
    (h2 : p ≠ 2) (h3 : p ≠ 3)
    (hv : v.asIdeal = Ideal.span {((p : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).c₄
          = exp (-2 : ℤ) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hu : ∀ s : ℤ, ¬ (p : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have hnd : ∀ q : ℕ, q.Prime → q ≠ p → ¬ (p : ℤ) ∣ (q : ℤ) := by
    intro q hq hqp hd
    have : p ∣ q := by exact_mod_cast hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 this).symm
  have h64 := hu (64 * m ^ 6) (fun h => by
    rcases hpz.dvd_or_dvd h with h' | h'
    · have : (p : ℤ) ∣ (2 : ℤ) ^ 6 := by norm_num; exact h'
      exact hnd 2 Nat.prime_two (Ne.symm h2) (by exact_mod_cast hpz.dvd_of_dvd_pow this)
    · exact hm (hpz.dvd_of_dvd_pow h'))
  have h48 := hu (48 * m ^ 2) (fun h => by
    rcases hpz.dvd_or_dvd h with h' | h'
    · have h48 : (48 : ℤ) = (2 : ℕ) ^ 4 * (3 : ℕ) := by norm_num
      rw [h48] at h'
      rcases hpz.dvd_or_dvd h' with h'' | h''
      · exact hnd 2 Nat.prime_two (Ne.symm h2) (hpz.dvd_of_dvd_pow h'')
      · exact hnd 3 Nat.prime_three (Ne.symm h3) h''
    · exact hm (hpz.dvd_of_dvd_pow h'))
  have hpv := dvr_val_prime v p hp hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    EnQ_Δ, EnQ_c₄, map_intCast]
  subst hnm
  constructor
  · rw [show ((64 * ((p : ℤ) * m) ^ 6 : ℤ) : v.adicCompletion ℚ) =
        (p : v.adicCompletion ℚ) ^ 6 * ((64 * m ^ 6 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, hpv, h64, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show ((48 * ((p : ℤ) * m) ^ 2 : ℤ) : v.adicCompletion ℚ) =
        (p : v.adicCompletion ℚ) ^ 2 * ((48 * m ^ 2 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, hpv, h48, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem En_LFunction_odd_pow (p : ℕ) (hp : p.Prime) (n m : ℤ) (hnm : n = p * m) (hm : ¬ (p : ℤ) ∣ m)
    (h2 : p ≠ 2) (h3 : p ≠ 3)
    (hv : v.asIdeal = Ideal.span {((p : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p) (k : ℕ) (hk : 1 ≤ k) :
    (EnQ n).LFunction (p ^ k) = 0 := by
  have hvals := En_vals_at_odd v p hp n m hnm hm h2 h3 hv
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
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht k]
  · rwa [hcard v, hpv] at hloc
  · intro j
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => (EnQ n).baseChange (w.adicCompletion ℚ)) hq ?_ j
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
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ p ^ j := hi ▸ dvd_pow_self _ hi0
    have h2' := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2'.trans hpv.symm)))
end EnOdd

#print axioms En_LFunction_odd_pow

/- /solve#3 step 2: THE FAMILY COEFFICIENT CLOSE, no sorry: for every squarefree n ≡ 1 mod 4 with 3 ∤ n,
L(E_n) = χ_n · L(32a) on every Dirichlet coefficient. -/
theorem En_LFunction_ppow_odd (p : ℕ) (hp : p.Prime) (n m : ℤ) (hnm : n = p * m) (hm : ¬ (p : ℤ) ∣ m)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (k : ℕ) (hk : 1 ≤ k) : (EnQ n).LFunction (p ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((p : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hpv]
  exact En_LFunction_odd_pow v p hp n m hnm hm h2 h3 hv hpv k hk

theorem En_bad_primes_sqfree (n : ℕ) (hn4 : n % 4 = 1) (hsq : Squarefree n) (h3n : ¬ 3 ∣ n) :
    ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ (n : ℤ)) →
      (EnQ n).LFunction (p ^ k) = χJ n p ^ k * E32Q.LFunction (p ^ k) := by
  intro p k hp hbad
  rcases k with _ | k
  · simp only [pow_zero]
    rw [(WeierstrassCurve.LFunction_isMultiplicative _).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative _).map_one, one_mul]
  · by_cases h2 : p = 2
    · subst h2
      have hodd : ¬ (2 : ℤ) ∣ ((n : ℕ) : ℤ) := by
        intro h
        have h' : (2 : ℕ) ∣ n := by exact_mod_cast h
        omega
      rw [En_LFunction_ppow_two n hodd (k + 1) (by omega), E32_LFunction_ppow_zero (k + 1) (by omega), mul_zero]
    · have hpn : (p : ℤ) ∣ (n : ℤ) := by tauto
      have hpn' : p ∣ n := by exact_mod_cast hpn
      obtain ⟨m, hm⟩ := hpn'
      have h3 : p ≠ 3 := by rintro rfl; exact h3n ⟨m, hm⟩
      have hpm : ¬ (p : ℤ) ∣ (m : ℤ) := by
        intro hd
        have hd' : p ∣ m := by exact_mod_cast hd
        obtain ⟨j, hj⟩ := hd'
        have := hsq p ⟨j, by rw [hm, hj]; ring⟩
        exact hp.one_lt.ne' (Nat.isUnit_iff.mp this)
      rw [En_LFunction_ppow_odd p hp n m (by rw [hm]; push_cast; ring) hpm h2 h3 (k + 1) (by omega),
        chiJ_bad n p (by omega) hp hpn, zero_pow (by omega), zero_mul]

/-- **THE FAMILY COEFFICIENT CLOSE**: CLEAN for every squarefree n ≡ 1 mod 4, 3 ∤ n. -/
theorem En_family_coeff_sqfree (n : ℕ) (hn4 : n % 4 = 1) (hsq : Squarefree n) (h3n : ¬ 3 ∣ n)
    (m : ℕ) (hm : m ≠ 0) : (EnQ n).LFunction m = χJ n m * E32Q.LFunction m :=
  En_coeff_match_J n hn4 (En_bad_primes_sqfree n hn4 hsq h3n) m hm

#print axioms En_family_coeff_sqfree

/- /solve#3: THE FAMILY CLOSE, reduced in the kernel. Infinitely many primes n ≡ 5 mod 8 (Dirichlet, CLEAN);
for each, weak BSD for E_n follows from its ε = -1 self-dual pair with nonzero log-moment + rank 1. -/
def famS : Set ℕ := {n | n.Prime ∧ n % 8 = 5}

theorem famS_infinite : famS.Infinite := by
  refine Set.infinite_iff_exists_gt.mpr (fun N => ?_)
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 8) (a := 5) (by decide) N
  refine ⟨p, ⟨hp, ?_⟩, hgt⟩
  have := congrArg ZMod.val hmod
  rwa [ZMod.val_natCast] at this

/-- The per-curve analytic + arithmetic input for E_n (the PAIR_n + rank_n gap, as data). -/
structure EnInput (n : ℕ) where
  P : WeakFEPair ℂ
  G : ℂ → ℂ
  hfg : P.g = P.f
  h0 : P.f₀ = 0
  hg : P.g₀ = 0
  hk : P.k = 2
  he : P.ε = -1
  hG : Differentiable ℂ G
  hG1 : G 1 ≠ 0
  hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = (EnQ n).toAffine.LSeries s
  F : ℝ → ℝ
  hF : ∀ x, P.f x = (F x : ℂ)
  hT : ∫ t in Set.Ioi (0 : ℝ), Real.log t * F t ≠ 0
  hrank : Module.finrank ℤ (EnQ n).toAffine.Point = 1

/-- Weak BSD for any E_n from its input (real proof: order 1 from the log-moment, then rank-1 assembly). -/
theorem En_weakBSD_of_input (n : ℕ) (I : EnInput n) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ n).toAffine := by
  have hord := selfdual_order_one_of_logint I.P I.hfg I.h0 I.hg I.hk I.he I.F I.hF I.hT
  exact weakBSD_of_order_one (EnQ n) I.P.Λ I.G (fun s => I.P.differentiableAt_Λ (Or.inr I.h0) (Or.inr I.hg)) I.hG I.hmatch hord I.hG1 I.hrank

/-- **THE FAMILY CLOSE**: given the per-n inputs, infinitely many congruent curves satisfy weak BSD. -/
theorem family_weakBSD_of_inputs (inp : ∀ n ∈ famS, EnInput n) :
    famS.Infinite ∧ ∀ n ∈ famS, WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ n).toAffine :=
  ⟨famS_infinite, fun n hn => En_weakBSD_of_input n (inp n hn)⟩

#print axioms family_weakBSD_of_inputs
