import TrueCM31GlobalLFunctionNativeLocalFactor
import Mathlib
namespace GPT6CM31TrueMaximalOrderBridge
open IsDedekindDomain
local instance : Fact (∀ r:ℚ,r^2≠(-31:ℚ)+0*r) := ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
variable (v:HeightOneSpectrum OK)
#synth Finite (IsLocalRing.ResidueField (Rv v))
#synth IsDiscreteValuationRing (Rv v)
#check IsLocalRing.residue
#check IsLocalRing.residueField
#check IsLocalRing.residueFieldAlgEquiv
#check Ideal.Quotient.lift
#check Ideal.Quotient.lift_mk
#check Ideal.Quotient.lift_algebraMap
#check IsField.toField
#check RingHom.injective
#check RingHom.injective_of_isField
#check RingHom.ker_eq_bot
#check Valuation.mem_maximalIdeal_iff
#check IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
#check NumberField.FinitePlace.norm_lt_one_iff_mem
#check Valued.valuedAdicCompletion_eq_valuation
#check IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation
#check Ideal.map_le_iff_le_comap
end GPT6CM31TrueMaximalOrderBridge
