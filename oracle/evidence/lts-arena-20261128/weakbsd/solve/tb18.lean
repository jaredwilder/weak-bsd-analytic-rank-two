import FormalConjectures.Millennium.BSD

/-! /solve step 18 (/thinkbigger) shot at the last wall, over ℚ: the residue field of the completed
integers at v has exactly p = primesEquiv v elements. Route: Mathlib's padicIntEquiv (v-adic integers
≃ ℤ_[p]) carries the residue field; ℤ_[p] has residue field ZMod p. -/

open IsDedekindDomain NumberField

#check @Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv
#check @PadicInt.residueField

theorem card_residueField_adicCompletionIntegers_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let e := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv]
  haveI : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]
