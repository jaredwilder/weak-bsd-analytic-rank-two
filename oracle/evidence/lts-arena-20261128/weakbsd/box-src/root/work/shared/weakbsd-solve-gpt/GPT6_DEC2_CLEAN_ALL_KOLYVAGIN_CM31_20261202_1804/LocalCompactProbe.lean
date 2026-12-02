import TrueCM31CompletionResidueInjection
import Mathlib
namespace GPT6CM31TrueMaximalOrderBridge
open IsDedekindDomain
local instance : Fact (∀ r:ℚ,r^2≠(-31:ℚ)+0*r) := ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
variable (v:HeightOneSpectrum OK)
#synth LocallyCompactSpace (Fv v)
#synth CompactSpace (Rv v)
#synth Finite (IsLocalRing.ResidueField (Rv v))
#synth Finite (OK ⧸ v.asIdeal)
#synth ProperSpace (Fv v)
#check Ideal.adicCompletion
#check IsLocalRing.ResidueField.map
#check IsLocalRing.ResidueField.mapEquiv
#check AdicCompletion.residueField_map_bijective_of_fg
#check IsLocalization.AtPrime.isLocalRing
#check IsLocalization.AtPrime.isDedekindDomain
#check IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap
#check NumberField.instLocallyCompactSpace
#check NumberField.instCompactSpace
end GPT6CM31TrueMaximalOrderBridge
