import GaloisSixExactUpToInverse
import Mathlib
open NumberField Ideal
variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
#synth Algebra (𝓞 K) (𝓞 E)
#synth IsScalarTower ℤ (𝓞 K) (𝓞 E)
#synth Module.Finite (𝓞 K) (𝓞 E)
#synth Module.Free ℤ (𝓞 K)
#synth Module.Free ℤ (𝓞 E)
#synth SMulCommClass (E ≃ₐ[K] E) ℤ (𝓞 E)
#synth SMulCommClass (E ≃ₐ[K] E) (𝓞 K) (𝓞 E)
#synth SMulCommClass (E ≃ₐ[ℚ] E) ℤ (𝓞 E)
#check MulSemiringAction.toAlgHom
#check AlgHom.IsArithFrobAt
#print AlgHom.IsArithFrobAt
#check Ideal.absNorm_apply
#check Submodule.cardQuot_apply
#check Ideal.absNorm_pow_inertiaDeg
#check IsArithFrobAt
#check AlgEquiv.restrictScalars
