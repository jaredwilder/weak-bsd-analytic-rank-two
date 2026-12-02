import Mathlib
open NumberField Ideal Filter Set IsDedekindDomain
#check FractionRing.liftAlgebra
#check isAlgebraic_of_isFractionRing
#check Algebra.IsAlgebraic.isSeparable
#check Algebra.IsSeparable.of_finite
#check Algebra.IsSeparable.of_charZero
#check IsFractionRing.isAlgebraic_iff
#check Ideal.absNorm_eq_zero_iff
#check Ideal.primesOver_nonempty
#check Ideal.ne_bot_of_liesOver_of_ne_bot
#check Set.Finite.image
#check Nat.le_of_dvd
#check Algebra.IsUnramifiedAt.of_restrictScalars
#check Ideal.ramificationIdx_eq_one_iff
#check Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
example : True := by
  letI := FractionRing.liftAlgebra (𝓞 K) (FractionRing (𝓞 L))
  haveI : Algebra.IsAlgebraic (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) :=
    isAlgebraic_of_isFractionRing (𝓞 K) (𝓞 L) (FractionRing (𝓞 K)) (FractionRing (𝓞 L))
  haveI : Algebra.IsSeparable (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) := inferInstance
  trivial
