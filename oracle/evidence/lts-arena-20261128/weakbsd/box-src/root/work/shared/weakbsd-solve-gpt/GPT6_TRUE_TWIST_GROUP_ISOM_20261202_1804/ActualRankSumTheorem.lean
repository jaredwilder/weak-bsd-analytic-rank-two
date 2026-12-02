import ActualQuadraticRankSumObstruction
/-! True original rank sum inequality for quadratic twists:
rank E2605(Q)+rank E80755(Q) ≤ rank E2605(Q(sqrt(-31))).
Kernel proved via actual plus/minus Galois signs and 2-torsion
kernel of the product group hom. No BSD or modular L-function
assumption and no false freeness of torsion-containing MW groups. -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd GPT6ActualAuxProduct
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq K31 := Classical.decEq _

private theorem actual_rational_2605_elliptic : (E2605.baseChange ℚ).IsElliptic := by
  have hh : E2605.baseChange ℚ=(curve ((2605:ℚ)^2)).toAffine := by
    ext <;> norm_num [E2605,FearlessSquarefreeAnalytic.W,
      FearlessSquarefreeCoeff.EnQ,curve,WeierstrassCurve.baseChange]
  rw [hh]
  exact curve_elliptic _ (by norm_num)

private theorem actual_rational_80755_elliptic : (E80755.baseChange ℚ).IsElliptic := by
  have hh : E80755.baseChange ℚ=(curve ((80755:ℚ)^2)).toAffine := by
    ext <;> norm_num [E80755,FearlessSquarefreeAnalytic.W,
      FearlessSquarefreeCoeff.EnQ,curve,WeierstrassCurve.baseChange]
  rw [hh]
  exact curve_elliptic _ (by norm_num)

/-- The arithmetic rank inequality is unconditional on the true
E2605 and E80755, and uses no rank/moment/GZK assumptions. -/
theorem true_E2605_E80755_quadratic_rank_sum_le :
  Module.finrank ℤ RA + Module.finrank ℤ RB ≤ Module.finrank ℤ CK := by
  letI : (E2605.baseChange ℚ).IsElliptic := actual_rational_2605_elliptic
  letI : (E80755.baseChange ℚ).IsElliptic := actual_rational_80755_elliptic
  letI : Module.Finite ℤ RA := Module.Finite.iff_addGroup_fg.mpr
    WeierstrassCurve.Affine.fg_point_of_numberField
  letI : Module.Finite ℤ RB := Module.Finite.iff_addGroup_fg.mpr
    WeierstrassCurve.Affine.fg_point_of_numberField
  letI : (E2605.baseChange K31).IsElliptic := by
    rw [original_E2605_base_eq_short]
    exact curve_elliptic _ (by norm_num)
  letI : Module.Finite ℤ CK := Module.Finite.iff_addGroup_fg.mpr
    WeierstrassCurve.Affine.fg_point_of_numberField
  have htrans := FearlessTransfer.rank_le_of_torsion_kernel (RA×RB) CK
    combinedRationalTwists.toIntLinearMap combinedRationalTwists_torsion_kernel
  have ht: Module.finrank ℤ RA + Module.finrank ℤ RB ≤
      Module.finrank ℤ (RA×RB) := by
    have hcard := rank_add_rank_le_rank_prod ℤ RA (M₁:=RB)
    have hNat := Cardinal.toNat_le_toNat hcard (Module.rank_lt_aleph0 ℤ (RA×RB))
    change Cardinal.toNat (Module.rank ℤ RA + Module.rank ℤ RB) ≤
      Module.finrank ℤ (RA×RB) at hNat
    rwa [Cardinal.toNat_add (Module.rank_lt_aleph0 ℤ RA)
      (Module.rank_lt_aleph0 ℤ RB)] at hNat
  exact ht.trans htrans

#print axioms true_E2605_E80755_quadratic_rank_sum_le
end
end GPT6TrueTwistScale
