

/-- E(K) is finite over a finite field. -/
theorem weierstrass_point_finite (K : Type*) [Field K] [Fintype K] [DecidableEq K] (E : WeierstrassCurve K) :
    Finite E.toAffine.Point := by
  classical
  let f : E.toAffine.Point → Option (K × K) := fun P =>
    match P with
    | .zero => none
    | @WeierstrassCurve.Affine.Point.some _ _ _ x y _ => some (x, y)
  have hf : Function.Injective f := by
    intro P Q hPQ
    cases P with
    | zero => cases Q with
      | zero => rfl
      | some h => simp [f] at hPQ
    | some hP => cases Q with
      | zero => simp [f] at hPQ
      | some hQ =>
        simp only [f, Option.some.injEq, Prod.mk.injEq] at hPQ
        obtain ⟨rfl, rfl⟩ := hPQ
        rfl
  exact Finite.of_injective f hf

/-- UNIVERSAL HASSE-FREE BOUND, any elliptic curve E over ℚ at any prime of good reduction: |a_p| ≤ p, where a_p is
    Mathlib's own L-function coefficient. -/
theorem LFunction_abs_le_of_good (E : WeierstrassCurve ℚ)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ)) :
    |E.LFunction (Rat.HeightOneSpectrum.primesEquiv v : ℕ)| ≤ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) := by
  rw [WeierstrassCurve.LFunction_apply_prime_of_good E v hgood]
  set p : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ) with hp
  have hpp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p :=
    card_residueField_adicCompletionIntegers_rat v
  haveI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact hpp.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := Fintype.ofFinite _
  classical
  set C := ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
    (v.adicCompletionIntegers ℚ) with hC
  have hub := weierstrass_card_point_le (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) C
  haveI := weierstrass_point_finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) C
  have hlb : 1 ≤ Nat.card C.toAffine.Point := Nat.card_pos_iff.mpr ⟨⟨WeierstrassCurve.Affine.Point.zero⟩, inferInstance⟩
  have hfc : Fintype.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
    rw [← Nat.card_eq_fintype_card, hcard]
  rw [hfc] at hub
  rw [abs_le]
  constructor <;> omega

#print axioms LFunction_abs_le_of_good
