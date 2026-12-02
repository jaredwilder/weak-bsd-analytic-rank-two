import Mathlib
/-! /solve run 5 step 1 (/impossible): the valuation bridge. In the DVR O = adicCompletionIntegers ℚ v
(v = (2)), the element 2 is irreducible (Valued.v 2 = exp(-1)), hence maximalIdeal O = span{2},
hence HeightOneSpectrum.valuation (maximalIdeal O) 2 = exp(-1). -/
open IsDedekindDomain WithZero IsDiscreteValuationRing

variable (v : HeightOneSpectrum ℤ)

theorem two_mem_integers (hv : v.asIdeal = Ideal.span {(2 : ℤ)}) :
    Valued.v (2 : v.adicCompletion ℚ) ≤ 1 := by
  rw [show (2 : v.adicCompletion ℚ) = ((2 : ℤ) : v.adicCompletion ℚ) by norm_cast]
  exact?

#check @Valuation.Integers.isUnit_iff_valuation_eq_one
#check @IsDiscreteValuationRing.irreducible_iff_uniformizer
#check @Irreducible.maximalIdeal_eq
#check @HeightOneSpectrum.adicCompletionIntegers.valuation_coe
