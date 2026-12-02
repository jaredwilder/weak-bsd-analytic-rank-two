import TripleCoordinateIdentity
import Mathlib
/-!
This is the ACTUAL elliptic-curve group-law endpoint: the algebraic
third-division polynomial is proven to equal X([3]Q) for an actual
Mathlib WeierstrassCurve.Affine.Point, not merely a proxy formula.
-/
namespace GPT6OddPrimeDivision
open WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

section Actual
variable {K:Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Genuine actual POINT triple, including equality of the resulting
Mathlib group element (not merely polynomial x-coordinate). -/
theorem true_three_point_from_polynomial
    (a u v:K) (ha:a≠0) (hv:v≠0)
    (hcurve:v^2=curveValue a u) (hψ:ψ₃ a u≠0)
    (E:WeierstrassCurve K) (hE:E=⟨0,0,0,-a^2,0⟩) :
    ∃ (hQ:E.toAffine.Nonsingular u v) (y3:K)
      (h3:E.toAffine.Nonsingular (φ₃ a u/(ψ₃ a u)^2) y3),
      (3:ℕ) • (Point.some u v hQ) =
          Point.some (φ₃ a u/(ψ₃ a u)^2) y3 h3 := by
  haveI : E.IsElliptic := by
    rw [hE]
    constructor
    apply isUnit_iff_ne_zero.mpr
    simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈,ha]
  have hQ : E.toAffine.Nonsingular u v := by
    apply equation_iff_nonsingular.mp
    apply (E.toAffine.equation_iff _ _).mpr
    rw [hE]
    simpa [sub_eq_add_neg,curveValue] using hcurve
  have hn : v ≠ E.toAffine.negY u v := by
    rw [hE]
    simp [WeierstrassCurve.Affine.negY]
    intro he
    apply hv
    linear_combination he/2
  have hsl : E.toAffine.slope u u v v=tangentSlope a u v := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hn,hE]
    simp only [WeierstrassCurve.Affine.negY]
    dsimp [tangentSlope]
    congr 1 <;> ring
  let X2 := E.toAffine.addX u u (E.toAffine.slope u u v v)
  let Y2 := E.toAffine.addY u u v (E.toAffine.slope u u v v)
  have h2 : E.toAffine.Nonsingular X2 Y2 :=
    WeierstrassCurve.Affine.nonsingular_add hQ hQ (by
      intro h; exact hn h.2)
  have hX2 : X2=doubledX a u v := by
    dsimp [X2,WeierstrassCurve.Affine.addX,doubledX]
    rw [hsl,hE]
    simp
    ring
  have hY2 : Y2=doubledY a u v := by
    dsimp [Y2,WeierstrassCurve.Affine.addY,doubledY]
    rw [hsl,hE]
    simp [doubledX]
    ring
  let Q : E.toAffine.Point := .some u v hQ
  have hQ2 : Q+Q=Point.some X2 Y2 h2 :=
    Point.add_of_Y_ne hn
  have hne : X2≠u := by
    rw [hX2]
    exact sub_ne_zero.mp (doubled_x_minus_u_ne_zero a u v hv hcurve hψ)
  have hsl3 : E.toAffine.slope X2 u Y2 v=chordSlope a u v := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
    rw [hX2,hY2]
    rfl
  let X3 := E.toAffine.addX X2 u (E.toAffine.slope X2 u Y2 v)
  let Y3 := E.toAffine.addY X2 u Y2 (E.toAffine.slope X2 u Y2 v)
  have h3 : E.toAffine.Nonsingular X3 Y3 :=
    WeierstrassCurve.Affine.nonsingular_add h2 hQ (by
      intro h; exact hne h.1)
  have hQ3 : (3:ℕ)•Q=Point.some X3 Y3 h3 := by
    calc
      (3:ℕ) • Q = (Q+Q)+Q := by rw [three_nsmul]; ac_rfl
      _ = Point.some X2 Y2 h2 + Point.some u v hQ := by rw [hQ2]
      _ = _ := Point.add_of_X_ne hne
  have hX3 : X3 = tripledX a u v := by
    dsimp [X3,tripledX]
    rw [hsl3,hX2,hE]
    simp [WeierstrassCurve.Affine.addX]
    ring
  have hX3' : X3=φ₃ a u/(ψ₃ a u)^2 :=
    hX3.trans (tripledX_true_division_polynomial a u v hv hcurve hψ)
  have h3' : E.toAffine.Nonsingular (φ₃ a u/(ψ₃ a u)^2) Y3 := by
    rw [←hX3']
    exact h3
  refine ⟨hQ,Y3,h3',?_⟩
  simpa only [Q,hX3'] using hQ3

#print axioms true_three_point_from_polynomial
end Actual
end GPT6OddPrimeDivision
