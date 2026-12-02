import CubicAvoidRamified
open NumberField Ideal GPT62Cyclic
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (p:P K)
#synth Finite ↑(p.asIdeal.primesOver (O L))
#synth Nonempty ↑(p.asIdeal.primesOver (O L))
#check Ideal.LiesOver.over
#check Ideal.LiesOver.under
#check Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.asIdeal (O L) (L ≃ₐ[K] L)
#check Fintype.equivFin
#check Fin.cast
#check Fin.castLE
#check Nat.card_coe_set_eq
#check Fintype.card_congr
#check Fintype.ofFinite
#check Ideal.IsPrime.under
#check Ideal.absNorm_pow_inertiaDeg
