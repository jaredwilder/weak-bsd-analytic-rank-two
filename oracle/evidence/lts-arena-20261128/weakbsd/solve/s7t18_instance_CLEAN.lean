import FormalConjectures.Millennium.BSD
namespace T
def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).toAffine
instance : WeierstrassCurve.IsElliptic E := by
  rw [WeierstrassCurve.isElliptic_iff]; unfold E; norm_num [WeierstrassCurve.Affine, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
#check (WeierstrassCurve.Affine.Rat.weakBSD E)
end T
