import UniformizationSurj
/-! Full complex point surjectivity and all positive multiplication maps. -/
namespace GPT62Night
open Complex PeriodPair FearlessGeometry WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 10000000
theorem actualHom_surjective (n:ℕ) (hn:0<n) : Function.Surjective (actualHom n hn) := by
  intro P
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y h =>
    obtain ⟨z,hz,hX⟩ := square_wp_surj (x/(scale n hn)^2)
    have hx : X n hn z=x := by
      rw [peer_X,hX]
      field_simp [scale_ne n hn]
    have hy : y^2=x^3-(n:ℂ)^2*x := by
      have hh := ((EC n).toAffine.equation_iff x y).mp h.1
      rw [EC_eq] at hh
      simpa [sub_eq_add_neg] using hh
    have hyy := XY_equation n hn z hz
    rw [hx,← hy] at hyy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hyy with hyz|hyz
    · refine ⟨z,?_⟩
      change FearlessGeometry.point n hn z=_
      unfold FearlessGeometry.point
      rw [dif_neg hz]
      simp only [Point.some.injEq]
      exact ⟨hx,hyz⟩
    · refine ⟨-z,?_⟩
      change FearlessGeometry.point n hn (-z)=_
      rw [peer_point_neg]
      unfold FearlessGeometry.point
      rw [dif_neg hz,Point.neg_some]
      simp only [Point.some.injEq]
      refine ⟨hx,?_⟩
      simp [WeierstrassCurve.Affine.negY,EC_eq,hyz]
theorem actual_complex_divisible (n:ℕ) (hn:0<n) (k:ℕ) (hk:k≠0)
    (P:(EC n).toAffine.Point) : ∃ Q:(EC n).toAffine.Point, k • Q=P := by
  obtain ⟨z,rfl⟩ := actualHom_surjective n hn P
  refine ⟨actualHom n hn (z/(k:ℂ)),?_⟩
  rw [← map_nsmul,nsmul_eq_mul]
  congr 1
  field_simp
#print axioms actualHom_surjective
#print axioms actual_complex_divisible
end GPT62Night
