import ActualNondegenerateTwist
import ActualQuadraticSplitting
/-! True arithmetic rank-three closure of E2605 over actual K31 from
the precisely stated rational rank-zero certificate on actual E80755.
This does not assume or prove the arithmetic rank-zero certificate.
It is not a proof of H1=0 or universal weak BSD. -/
namespace BSDQuadraticFixed
open WeierstrassCurve WeierstrassCurve.Affine GPT6ActualAuxProduct
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance : DecidableEq K31 := Classical.decEq _

/-- The nonzero-Y rational-point criterion is precisely strong enough
for actual quadratic E2605 Mordell–Weil rank three over K31. -/
theorem true_E2605_K31_rank_three_of_aux80755_rational_nondegeneracy_absent
    (haux:∀ X Y:ℚ, Y^2=X^3-80755^2*X → Y=0) :
    Module.finrank ℤ (B31 E2605)=3 := by
  have hminus : ∀ z:BMinus E2605,z=0 := by
    intro z
    by_contra hz
    obtain ⟨X,Y,P,heq,hy,_,_⟩:=anti_class_nonzero_twist_y_ne_zero z hz
    exact hy (haux X Y heq)
  haveI : Unique (BMinus E2605) where
    default := 0
    uniq x := (hminus x).symm
  have hcard:Nat.card (BQ E2605)=27 := by
    obtain ⟨e,he⟩ := E2605_K31_mod_three_rational_plus_minus
    calc
      Nat.card (BQ E2605) = Nat.card (AQ E2605 × BMinus E2605) := Nat.card_congr e.toEquiv
      _ = 27 := by simp [Nat.card_prod,he]
  have hEll: (E2605.baseChange K31).IsElliptic := by
    rw [BSDSeedSaturation.E31_rational_base_eq]
    exact CrossCloseOdd.curve_elliptic (6786025:K31) (by norm_num)
  letI : (E2605.baseChange K31).IsElliptic := hEll
  haveI : Module.Finite ℤ (B31 E2605) :=
    Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField
  have hNo3 : ∀ P:B31 E2605, 3 • P=0→P=0 := by
    have he: E2605.baseChange K31=BSDSeedSaturation.E31.baseChange K31 :=
      BSDSeedSaturation.E31_rational_base_eq.trans BSDSeedSaturation.E31_base_self.symm
    cases he
    exact BSDSeedSaturation.actual_K31_no_three_torsion
  have hc := exact_card_mod_three_of_no_three_torsion (B31 E2605) hNo3
  change Nat.card (BQ E2605) = 3 ^ Module.finrank ℤ (B31 E2605) at hc
  rw [hcard] at hc
  have heq : 3 ^ Module.finrank ℤ (B31 E2605)=3^3 := by omega
  exact Nat.pow_right_injective (by norm_num : 1<(3:ℕ)) heq

#print axioms true_E2605_K31_rank_three_of_aux80755_rational_nondegeneracy_absent
end
end BSDQuadraticFixed
