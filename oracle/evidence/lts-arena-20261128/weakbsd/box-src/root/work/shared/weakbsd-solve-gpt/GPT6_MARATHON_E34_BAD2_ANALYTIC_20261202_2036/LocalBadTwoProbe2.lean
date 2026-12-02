import E34ParityDiscriminantObstruction
import Mathlib
#check Ideal.IsPrime.mem_of_pow_mem
#check Ideal.IsPrime.mem_or_mem
#check Ideal.IsMaximal.isPrime
#check Ideal.IsMaximal.isPrime'
#check IsLocalRing.maximalIdeal.isMaximal
#check IsLocalRing.maximalIdeal
#check IsDiscreteValuationRing.maximalIdeal
#check IsDedekindDomain.HeightOneSpectrum.asIdeal
#check IsDiscreteValuationRing.maximalIdeal
#check IsDiscreteValuationRing.maximalIdeal_eq_maximalIdeal
#check IsDedekindDomain.HeightOneSpectrum.mem_asIdeal
#check WeierstrassCurve.integralModel_c₄_eq
#check WeierstrassCurve.integralModel_c₆_eq
#check WeierstrassCurve.integralModel_Δ_eq
#check WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral
#check IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
#check WithZero.exp_lt_exp
#check IsFractionRing.injective
#check Ideal.IsPrime.mem_of_pow_mem
#check Ideal.IsMaximal.isPrime
#check IsLocalRing.maximalIdeal_unique
#check IsLocalRing.eq_maximalIdeal
#check IsLocalRing.maximalIdeal_isMaximal
example (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] : (IsLocalRing.maximalIdeal R).IsPrime := by infer_instance
example (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] : (IsLocalRing.maximalIdeal R).IsMaximal := by infer_instance
