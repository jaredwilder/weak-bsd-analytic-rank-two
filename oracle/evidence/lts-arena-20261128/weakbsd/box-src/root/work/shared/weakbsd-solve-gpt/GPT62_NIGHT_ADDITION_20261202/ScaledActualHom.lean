import GenericAddExtension
import CMTraceMap
/-! Full group addition for the peer's exact scaled congruent-number point
map. No replacement model, no parameter change, no extra analytic premise. -/
namespace GPT62Night
open Complex Filter Set PeriodPair WeierstrassCurve WeierstrassCurve.Affine FearlessGeometry
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem slope_scale (a x y u v : ℂ) (ha:a≠0) (hx:x≠u) :
    slope (a^2*x) (a^3*y) (a^2*u) (a^3*v) = a*slope x y u v := by
  unfold slope
  have he : a^2*x-a^2*u=a^2*(x-u) := by ring
  rw [he]
  field_simp [ha,sub_ne_zero.mpr hx]
  <;> ring

theorem chordX_scale (a x y u v : ℂ) (ha:a≠0) (hx:x≠u) :
    chordX (a^2*x) (a^3*y) (a^2*u) (a^3*v) = a^2*chordX x y u v := by
  unfold chordX
  rw [slope_scale _ _ _ _ _ ha hx]
  ring

theorem chordY_scale (a x y u v : ℂ) (ha:a≠0) (hx:x≠u) :
    chordY (a^2*x) (a^3*y) (a^2*u) (a^3*v) = a^3*chordY x y u v := by
  unfold chordY
  rw [slope_scale _ _ _ _ _ ha hx,chordX_scale _ _ _ _ _ ha hx]
  ring

theorem peer_X (n:ℕ) (hn:0<n) (z:ℂ) : X n hn z=(scale n hn)^2*X0 square z := rfl
theorem peer_Y (n:ℕ) (hn:0<n) (z:ℂ) : Y n hn z=(scale n hn)^3*Y0 square z := by
  unfold Y Y0
  ring

theorem peer_point_neg (n:ℕ) (hn:0<n) (z:ℂ) :
    FearlessGeometry.point n hn (-z) = -FearlessGeometry.point n hn z := by
  by_cases hz:z∈square.lattice
  · have hh: -z∈square.lattice := neg_mem hz
    rw [(FearlessGeometry.point_zero_iff n hn _).mpr hh,
      (FearlessGeometry.point_zero_iff n hn _).mpr hz,neg_zero]
  · have hh : -z∉square.lattice := by simpa using hz
    unfold FearlessGeometry.point
    rw [dif_neg hh,dif_neg hz,Point.neg_some]
    simp only [Point.some.injEq]
    constructor
    · unfold X
      rw [square.weierstrassP_neg]
    · unfold Y WeierstrassCurve.Affine.negY
      rw [square.derivWeierstrassP_neg]
      simp [EC_eq]
      ring

theorem peer_point_add_generic (n:ℕ) (hn:0<n) {z w:ℂ}
    (hz:z∉square.lattice) (hw:w∉square.lattice) (hneq:X0 square z≠X0 square w) :
    FearlessGeometry.point n hn (z+w) =
      FearlessGeometry.point n hn z + FearlessGeometry.point n hn w := by
  have hzw := sum_off_lattice square hneq
  let a := scale n hn
  have ha : a≠0 := scale_ne n hn
  have hX : X n hn z≠X n hn w := by
    intro he
    apply hneq
    exact mul_left_cancel₀ (pow_ne_zero 2 ha) he
  unfold FearlessGeometry.point
  rw [dif_neg hz,dif_neg hw,dif_neg hzw,Point.add_of_X_ne hX]
  simp only [Point.some.injEq]
  have hs : (EC n).toAffine.slope (X n hn z) (X n hn w) (Y n hn z) (Y n hn w) =
      slope (X n hn z) (Y n hn z) (X n hn w) (Y n hn w) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hX]
    unfold slope
    rw [← neg_div_neg_eq]
  constructor
  · unfold WeierstrassCurve.Affine.addX
    rw [hs]
    simp only [EC_eq,WeierstrassCurve.toAffine,zero_mul,sub_zero,add_zero]
    change X n hn (z+w) = chordX (X n hn z) (Y n hn z) (X n hn w) (Y n hn w)
    simp only [peer_X,peer_Y]
    rw [chordX_scale _ _ _ _ _ (scale_ne n hn) hneq]
    rw [addition_X square hw hz hzw hneq]
    rfl
  · unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negAddY WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.addX
    rw [hs]
    simp only [EC_eq,WeierstrassCurve.toAffine,zero_mul,zero_sub,sub_zero]
    have h : Y n hn (z+w) = chordY (X n hn z) (Y n hn z) (X n hn w) (Y n hn w) := by
      simp only [peer_X,peer_Y]
      rw [chordY_scale _ _ _ _ _ (scale_ne n hn) hneq]
      rw [addition_Y square hw hz hzw hneq]
      rfl
    rw [h]
    unfold chordY chordX
    ring

theorem peer_point_add (n:ℕ) (hn:0<n) (z w:ℂ) :
    FearlessGeometry.point n hn (z+w) =
      FearlessGeometry.point n hn z + FearlessGeometry.point n hn w :=
  extend_add_of_generic square (FearlessGeometry.point n hn)
    (fun z hz => (FearlessGeometry.point_zero_iff n hn z).mpr hz)
    (peer_point_neg n hn) (FearlessGeometry.point_periodic n hn)
    (fun hz hw hneq => peer_point_add_generic n hn hz hw hneq) z w

noncomputable def actualHom (n:ℕ) (hn:0<n) : ℂ →+ (EC n).toAffine.Point where
  toFun := FearlessGeometry.point n hn
  map_zero' := (FearlessGeometry.point_zero_iff n hn 0).mpr (zero_mem _)
  map_add' := peer_point_add n hn

#print axioms peer_point_add_generic
#print axioms peer_point_add
#print axioms actualHom
end GPT62Night
