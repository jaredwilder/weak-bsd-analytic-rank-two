import Mathlib
open NumberField Ideal Filter Set IsDedekindDomain
open scoped Pointwise
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
#synth Algebra (𝓞 K) (𝓞 L)
#synth Module.Finite (𝓞 K) (𝓞 L)
#synth FaithfulSMul (𝓞 K) (𝓞 L)
#synth Module.Flat (𝓞 K) (𝓞 L)
#synth MulSemiringAction (L ≃ₐ[K] L) (𝓞 L)
#synth IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L)
#check Ideal.inertiaDegIn_eq_inertiaDeg
#check Ideal.ramificationIdxIn_eq_ramificationIdx
#check Ideal.ramificationIdxIn_ne_zero
#check Ideal.inertiaDegIn_ne_zero
#check Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
#check Nat.dvd_prime
#check Nat.Prime.eq_one_or_self_of_dvd
#check Nat.Prime.eq_one_or_self_of_dvd
#check Nat.dvd_of_mod_eq_zero
#check Nat.Coprime.mul_dvd_of_dvd_of_dvd
#check Ideal.inertiaDeg_tower
#check Ideal.ramificationIdx_tower
#check Ideal.finite_ramified
#check Ideal.finite_ramificationIdx_ne_one
#check Ideal.IsUnramified
#check Ideal.isUnramified_iff
#check Ideal.ramificationIdx_eq_one_of_not_dvd_discr
#check IsArithFrobAt
#check IsArithFrobAt.exists
#check IsArithFrobAt.orderOf
