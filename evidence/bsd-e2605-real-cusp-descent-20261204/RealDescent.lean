import CMConjMatrices
namespace BSDReal
open Complex FearlessGeometry WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 6000000
abbrev ER := (BSDTwist.E.toAffine.baseChange ℝ).Point
def embReal : ER →+ (EC 2605).toAffine.Point :=
  Point.baseChange (W':=BSDTwist.E.toAffine) ℝ ℂ
theorem embReal_injective : Function.Injective embReal :=
  Point.map_injective (W':=BSDTwist.E.toAffine) (Algebra.ofId ℝ ℂ)
theorem fixed_real_lift (P:(EC 2605).toAffine.Point) (hP:conjPoint P=P) :
    ∃! Q:ER, embReal Q=P := by
  have he : ∃ Q:ER, embReal Q=P := by
    cases P with
    | zero => exact ⟨0,map_zero _⟩
    | some x y h =>
      rw [conjPoint,Point.map_some,Point.some.injEq] at hP
      have hx : (x.re:ℂ)=x := Complex.conj_eq_iff_re.mp hP.1
      have hy : (y.re:ℂ)=y := Complex.conj_eq_iff_re.mp hP.2
      have hn : (BSDTwist.E.toAffine.baseChange ℝ).Nonsingular x.re y.re := by
        apply (BSDTwist.E.toAffine.baseChange_nonsingular (Algebra.ofId ℝ ℂ).injective x.re y.re).mp
        change (EC 2605).toAffine.Nonsingular (x.re:ℂ) (y.re:ℂ)
        rwa [hx,hy]
      refine ⟨Point.some x.re y.re hn,?_⟩
      change Point.map (W':=BSDTwist.E.toAffine) (Algebra.ofId ℝ ℂ) (Point.some x.re y.re hn)=_
      rw [Point.map_some,Point.some.injEq]
      exact ⟨hx,hy⟩
  obtain ⟨Q,hQ⟩:=he
  exact ⟨Q,hQ,fun R hR=>embReal_injective (hR.trans hQ.symm)⟩
theorem cm_trace_real_lift (m:ℂ) (hm:cj m=m) (hp:periodOK m) :
    ∃! Q:ER, embReal Q=cmSum m :=
  fixed_real_lift _ (cm_trace_real m hm hp)
theorem cm_principal_real_lift (m:ℂ) (hm:cj m=m) (hp:periodOK m) :
    ∃! Q:ER, embReal Q=cmPoint m 0 := by
  apply fixed_real_lift
  have H := cm_conj_perm m hm hp 0
  have he : perm (0:Fin 3)=0 := by decide
  rwa [he] at H
theorem normalized_real_cm_trace :
    ∃ m:ℂ,m≠0 ∧ cj m=m ∧ periodOK m ∧
      (∃ z w:ℂ,0<z.im ∧ 0<w.im ∧ phi 2605 (by decide) m z≠phi 2605 (by decide) m w) ∧
      (∃! Q:ER,embReal Q=cmSum m) := by
  obtain ⟨m,hm,hc,hp⟩:=exists_real_scale
  exact ⟨m,hm,hc,hp,BSDTwist.phi_nonconstant m hm,cm_trace_real_lift m hc hp⟩
#print axioms fixed_real_lift
#print axioms cm_trace_real_lift
#print axioms cm_principal_real_lift
#print axioms normalized_real_cm_trace
end
end BSDReal
