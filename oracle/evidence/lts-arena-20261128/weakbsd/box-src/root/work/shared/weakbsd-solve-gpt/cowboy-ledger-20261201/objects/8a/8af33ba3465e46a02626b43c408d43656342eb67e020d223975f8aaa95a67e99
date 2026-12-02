import FormalConjectures.Millennium.BSD
import Mathlib
/-! Multiplicativity of the rational elliptic Euler product, independently
re-extracted from the prime-to-local-field equivalence in
GPT6Step02FullAnalyticBridge.lean (whose source credits Stepanov-proof authors). -/
namespace GPT62RationalEulerMult
open NumberField IsDedekindDomain

private lemma residue_card (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

theorem elliptic_euler_mult (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative := by
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let g : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun v => (E.baseChange (v.adicCompletion ℚ)).localPowerSeries
      (v.adicCompletionIntegers ℚ)
  let loc : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ :=
    fun v => ArithmeticFunction.ofPowerSeries (q v) (g v)
  have heq : E.LFunction = ArithmeticFunction.eulerProduct loc := by
    unfold WeierstrassCurve.LFunction
    congr 1
    funext v
    unfold WeierstrassCurve.localEulerFactor
    rw [residue_card v]
  rw [heq]
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro v
  apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
  · exact (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow
  · dsimp [g, WeierstrassCurve.localPowerSeries]
    exact PowerSeries.constantCoeff_invOfUnit _ 1

#print axioms elliptic_euler_mult
end GPT62RationalEulerMult
