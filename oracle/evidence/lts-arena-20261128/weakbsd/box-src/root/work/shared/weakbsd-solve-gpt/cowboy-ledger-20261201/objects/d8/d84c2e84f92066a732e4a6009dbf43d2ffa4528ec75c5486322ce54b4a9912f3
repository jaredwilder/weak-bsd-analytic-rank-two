import FormalConjectures.Millennium.BSD
namespace C36
def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve ℚ).toAffine
instance : WeierstrassCurve.IsElliptic E := by
  rw [WeierstrassCurve.isElliptic_iff]; unfold E; norm_num [WeierstrassCurve.Affine, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
#check (WeierstrassCurve.Affine.Rat.weakBSD E)
end C36
