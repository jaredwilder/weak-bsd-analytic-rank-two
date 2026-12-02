import Mathlib
-- thinkbigger: the congruent-number family E_n : y^2 = x^3 - n^2 x
def En (n : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -n^2, 0⟩
theorem En_Δ (n : ℚ) : (En n).Δ = 64 * n^6 := by
  simp [En, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
instance En_elliptic (n : ℚ) [NeZero n] : (En n).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, En_Δ]; exact Ne.isUnit (by have := NeZero.ne n; positivity)
#print axioms En_elliptic
