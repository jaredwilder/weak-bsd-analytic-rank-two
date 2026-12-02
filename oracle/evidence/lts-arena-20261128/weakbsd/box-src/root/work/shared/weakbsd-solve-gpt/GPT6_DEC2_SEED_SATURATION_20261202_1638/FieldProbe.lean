import SeedSaturation
import CM71Kummer
import HeegnerFullResidual
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic CrossCloseKummerFp CrossCloseKrull
open GPT6ActualAuxProduct
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance : DecidableEq K31 := Classical.decEq _
#synth FiniteDimensional ℚ K31
#synth NumberField K31
#check IsAddFG
#check AddGroup.FG
#check IsAddFG.fg
#check CrossCloseHeegner31.heegner_residual_scalar
#check CrossCloseHeegner31.heegner_residual_card
#check CrossCloseElliptic.rationalKummer
#check CrossCloseElliptic.rationalKummer_injective
#check CrossCloseKrull.actual_elliptic_kummer_class_continuous
#check CrossCloseOdd.congruent_triple_surjective
#check CrossCloseOdd.base_curve_eq
#check CrossCloseOdd.curve
#check CrossCloseKummerFp.fixed
#check WeierstrassCurve.IsElliptic.baseChange
#check WeierstrassCurve.isElliptic_baseChange
#check CrossCloseElliptic.galois_smul_eq
#check CrossCloseElliptic.rationalFixedHom
#check CrossCloseKummerFp.torsion
#check AddGroup.fg_iff
#check NumberField.mk
end
