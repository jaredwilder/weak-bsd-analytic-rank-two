import ActualAddSubCoordinates
import TriplingGroup
/-! True group-theoretic secant x-coordinate bridge for actual elliptic
points (rather than a formal polynomial map). -/
namespace FullBSDHeight
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
variable (b x1 y1 x2 y2:K)
variable (h1:(curve b).toAffine.Nonsingular x1 y1)
variable (h2:(curve b).toAffine.Nonsingular x2 y2)
variable (hx:x1≠x2)
include hx

theorem actual_short_secant_slope_plus :
  ((curve b).toAffine.slope x1 x2 y1 y2) =
   (y1-y2)/(x1-x2) := by
  exact Affine.slope_of_X_ne hx

theorem actual_short_secant_addX_plus :
  ((curve b).toAffine.addX x1 x2 ((curve b).toAffine.slope x1 x2 y1 y2)) =
   plusx x1 x2 y1 y2 := by
  rw [actual_short_secant_slope_plus b x1 y1 x2 y2 hx]
  simp [plusx,Affine.addX,curve]

theorem actual_short_point_add_plus :
  ∃ (y:K) (hy:(curve b).toAffine.Nonsingular (plusx x1 x2 y1 y2) y),
    Point.some x1 y1 h1 + Point.some x2 y2 h2 =
      Point.some (plusx x1 x2 y1 y2) y hy := by
  let E := (curve b).toAffine
  let y := E.addY x1 x2 y1 (E.slope x1 x2 y1 y2)
  have he : E.Nonsingular (E.addX x1 x2 (E.slope x1 x2 y1 y2)) y :=
    Affine.nonsingular_add h1 h2 (fun xy => hx xy.1)
  have hy : E.Nonsingular (plusx x1 x2 y1 y2) y := by
    rw [←actual_short_secant_addX_plus b x1 y1 x2 y2 hx]
    exact he
  refine ⟨y,hy,?_⟩
  rw [Point.add_of_X_ne hx,Point.some.injEq]
  exact ⟨actual_short_secant_addX_plus b x1 y1 x2 y2 hx,rfl⟩

theorem actual_short_point_sub_minus :
  ∃ (y:K) (hy:(curve b).toAffine.Nonsingular (minusx x1 x2 y1 y2) y),
    Point.some x1 y1 h1 - Point.some x2 y2 h2 =
      Point.some (minusx x1 x2 y1 y2) y hy := by
  let E := (curve b).toAffine
  have hn : E.Nonsingular x2 (E.negY x2 y2) :=
    (Affine.nonsingular_neg x2 y2).mpr h2
  have hneg : E.negY x2 y2 = -y2 := by
    simp [E,curve,Affine.negY]
  have h2n : E.Nonsingular x2 (-y2) := hneg ▸ hn
  obtain ⟨y,hy,hplus⟩:=actual_short_point_add_plus b x1 y1 x2 (-y2) h1 h2n hx
  have hcx : plusx x1 x2 y1 (-y2) = minusx x1 x2 y1 y2 := by
    simp [plusx,minusx]
  have hy2 : E.Nonsingular (minusx x1 x2 y1 y2) y := hcx ▸ hy
  refine ⟨y,hy2,?_⟩
  rw [sub_eq_add_neg]
  have hh : (-Point.some x2 y2 h2) = Point.some x2 (-y2) h2n := by
    rw [Point.neg_some,Point.some.injEq]
    exact ⟨rfl,hneg⟩
  rw [hh]
  exact hplus.trans ((Point.some.injEq _ _ _ _ _ _).mpr ⟨hcx,rfl⟩)

#print axioms actual_short_point_sub_minus

#print axioms actual_short_secant_addX_plus
#print axioms actual_short_point_add_plus
end
end FullBSDHeight
