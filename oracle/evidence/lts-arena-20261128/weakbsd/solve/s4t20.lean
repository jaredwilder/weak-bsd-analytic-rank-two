import Mathlib
/-! /solve run 4 step 20 probe: the bridge between the completion's Valued.v and the
HeightOneSpectrum valuation of its own DVR (the one Mathlib's reduction types use). -/
open IsDedekindDomain
#check @IsDiscreteValuationRing.maximalIdeal
#check @HeightOneSpectrum.adicCompletionIntegers.isDiscreteValuationRing
#check @Valuation.IsEquiv
#check @IsDiscreteValuationRing.HeightOneSpectrum.valuation_eq
#check @HeightOneSpectrum.valuation_eq_intValuationDef
#check @IsDiscreteValuationRing.maximalIdeal_valuation
