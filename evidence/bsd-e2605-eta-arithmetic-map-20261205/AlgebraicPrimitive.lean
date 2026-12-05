import TorsionTranslate
import ActualCM
/-! Genuine arithmetic descent of the level-32 primitive at algebraic j. -/
namespace BSDArith
open Complex hiding eta
open UpperHalfPlane hiding I
open BSDCM ModularForm EisensteinSeries FearlessGeometry
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1500000
abbrev A := ↥(algebraicClosure ℚ ℂ)
abbrev E1 := FearlessSquarefreeAnalytic.W 1
def embA : (E1.toAffine.baseChange A).Point →+ (EC 1).toAffine.Point :=
  Point.baseChange (W':=E1.toAffine) A ℂ
theorem affine_lift (x y:ℂ) (hx:IsIntegral ℚ x) (hy:IsIntegral ℚ y)
    (h:(EC 1).toAffine.Nonsingular x y) :
    ∃ Q:(E1.toAffine.baseChange A).Point, embA Q=Point.some x y h := by
  let u:A:=⟨x,hx⟩
  let v:A:=⟨y,hy⟩
  have hn : (E1.toAffine.baseChange A).Nonsingular u v := by
    apply (E1.toAffine.baseChange_nonsingular (Algebra.ofId A ℂ).injective u v).mp
    exact h
  exact ⟨Point.some u v hn,rfl⟩
theorem translate_lift (b:ℂ) (hb:b+b∈square.lattice) :
    ∃ Q:(E1.toAffine.baseChange A).Point, embA Q=point 1 (by decide) b := by
  by_cases hl:b∈square.lattice
  · exact ⟨0,by rw [map_zero,(point_zero_iff 1 (by decide) _).mpr hl]⟩
  have ht := (point_zero_iff 1 (by decide) (b+b)).mpr hb
  rw [GPT62Night.peer_point_add,add_eq_zero_iff_eq_neg] at ht
  unfold point at ht
  rw [dif_neg hl,Point.neg_some,Point.some.injEq] at ht
  have hy : Y 1 (by decide) b=0 := by
    have H := ht.2
    rw [EC_eq] at H
    simp [WeierstrassCurve.Affine.negY] at H
    linear_combination H/2
  have hx := XY_equation 1 (by decide) b hl
  rw [hy] at hx
  have hfact : X 1 (by decide) b*(X 1 (by decide) b-1)*(X 1 (by decide) b+1)=0 := by
    push_cast at hx
    linear_combination -hx
  have hxi : IsIntegral ℚ (X 1 (by decide) b) := by
    rcases mul_eq_zero.mp hfact with h|h
    · rcases mul_eq_zero.mp h with h|h
      · rw [h]; simpa using BSDCM.rat_int 0
      · rw [sub_eq_zero.mp h]; simpa using BSDCM.rat_int 1
    · have he : X 1 (by decide) b = -1 := by linear_combination h
      rw [he]; simpa using BSDCM.rat_int (-1)
  unfold point
  rw [dif_neg hl]
  apply affine_lift _ _ hxi
  · rw [hy]; simpa using BSDCM.rat_int 0
theorem algebraic_primitive (z:UpperHalfPlane) (hj:IsAlgebraic ℚ (BSDCM.j (L z))) :
    ∃ Q:(E1.toAffine.baseChange A).Point, embA Q=point 1 (by decide) (a*BSDTwist.G z) := by
  obtain ⟨b,hb,hmatch⟩:=torsion_translate_match
  obtain ⟨R,hR⟩:=translate_lift b hb
  obtain ⟨hl,hx,hy⟩:=hmatch z
  have hp : ∃ T:(E1.toAffine.baseChange A).Point, embA T=point 1 (by decide) (W b z) := by
    unfold point
    rw [dif_neg hl]
    apply affine_lift
    · rw [hx]; exact Xr_algebraic z hj
    · rw [hy]; exact Yc_algebraic z hj
  obtain ⟨T,hT⟩:=hp
  refine ⟨T-R,?_⟩
  rw [map_sub,hT,hR]
  unfold W
  rw [GPT62Night.peer_point_add,add_sub_cancel_right]
theorem twice_algebraic (z:UpperHalfPlane) (hj:IsAlgebraic ℚ (BSDCM.j (L z))) :
    IsAlgebraic ℚ (BSDCM.j (L (twice z))) := by
  rw [(two_formula z).2]
  have hi := (h_algebraic z hj).isIntegral
  have hinv := (h_algebraic z hj).inv.isIntegral
  rw [div_eq_mul_inv]
  exact (((hi.add (by simpa using BSDCM.rat_int 16)).pow 3).mul hinv).isAlgebraic
theorem actual_CM_primitive (i:Fin 3) :
    ∃ Q:(E1.toAffine.baseChange A).Point,
      embA Q=point 1 (by decide) (a*BSDTwist.G (4*FearlessGeometry.tau i)) := by
  let z:UpperHalfPlane:=⟨FearlessGeometry.tau i,FearlessGeometry.tau_pos i⟩
  have hj : IsAlgebraic ℚ (BSDCM.j (L z)) := all_actual_CM_j_algebraic i
  have H := algebraic_primitive (twice (twice z)) (twice_algebraic _ (twice_algebraic _ hj))
  obtain ⟨Q,hQ⟩:=H
  refine ⟨Q,?_⟩
  have he : ((twice (twice z):UpperHalfPlane):ℂ)=4*FearlessGeometry.tau i := by change 2*(2*FearlessGeometry.tau i)=_; ring
  rwa [he] at hQ
#print axioms translate_lift
#print axioms algebraic_primitive
#print axioms actual_CM_primitive
end
end BSDArith
