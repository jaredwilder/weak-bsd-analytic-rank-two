import Mathlib
open NumberField Ideal Filter Set IsDedekindDomain
#check Ideal.finite_setOfPred_absNorm_le
#check Ideal.finite_setOfPred_absNorm_lt
#check Set.finite_Iic
#check Set.finite_Icc
#check Set.Finite.preimage
#check Set.Finite.image
#check Set.finite_coe_iff
#check Ideal.Quotient.finite
#check Ideal.primesOver_nonempty
#check Ideal.LiesOver
#check Ideal.LiesOver.over
#check IsDedekindDomain.HeightOneSpectrum.asIdeal
#check IsDedekindDomain.HeightOneSpectrum.ext
#check Ideal.ramificationIdxIn_ne_zero
#check Ideal.inertiaDegIn_ne_zero
#check Set.Finite.diff
#check Set.Finite.union
#check Set.finite_setOf_finite
#check Set.Finite.of_finite_image
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
#synth Algebra.IsSeparable (FractionRing (𝓞 K)) (FractionRing (𝓞 L))
#synth Algebra.IsIntegral (𝓞 K) (𝓞 L)
#synth Algebra.EssFiniteType (𝓞 K) (𝓞 L)
#synth Finite (L ≃ₐ[K] L)
