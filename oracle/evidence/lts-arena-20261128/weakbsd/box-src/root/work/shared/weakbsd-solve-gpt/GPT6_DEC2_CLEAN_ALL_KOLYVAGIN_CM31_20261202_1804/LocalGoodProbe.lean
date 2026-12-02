import TrueCM31AdicDiscriminantUnit
import Mathlib
namespace GPT6CM31TrueMaximalOrderBridge
open IsDedekindDomain
local instance : Fact (∀ r:ℚ,r^2≠(-31:ℚ)+0*r) := ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
variable (v : IsDedekindDomain.HeightOneSpectrum OK)
#synth NumberField K
#synth IsDedekindDomain OK
#synth Module.Free ℤ OK
#synth Module.Finite ℤ OK
#synth Finite (OK ⧸ v.asIdeal)
#synth Field (v.adicCompletion K)
#synth NontriviallyNormedField (v.adicCompletion K)
#synth IsDiscreteValuationRing (v.adicCompletionIntegers K)
#synth IsFractionRing (v.adicCompletionIntegers K) (v.adicCompletion K)
#check Valued.integer.isUnit_iff_norm_eq_one
#check Valued.integer.mem_iff
#check WithZeroMulInt.toNNReal_strictMono
#check (WithZeroMulInt.toNNReal_strictMono)
#check IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem
#check NumberField.FinitePlace.norm_eq_one_iff_notMem
#check ValuationSubring.valuation_eq_one_iff
#check IsDiscreteValuationRing.maximalIdeal
#check IsDiscreteValuationRing.valuation_Δ_aux_eq_of_isIntegral
#check ValuationSubring.valuation
#check ValuationSubring.isUnit_iff
#check WeierstrassCurve.IsIntegral
#check WeierstrassCurve.IsMinimal
#check WeierstrassCurve.HasGoodReduction
end GPT6CM31TrueMaximalOrderBridge
