import FormalConjectures.Millennium.BSD
import Mathlib
/-! Multiplicativity of the actual elliptic Euler product over a number field. -/
namespace GPT62EulerMultiplicative
theorem elliptic_euler_multiplicative
    {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) :
    E.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro v
  unfold WeierstrassCurve.localEulerFactor
  apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
  · classical
    letI : Fintype (IsLocalRing.ResidueField (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K v)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.isPrimePow_card _
  · simp [WeierstrassCurve.localPowerSeries]
#print axioms elliptic_euler_multiplicative
end GPT62EulerMultiplicative
