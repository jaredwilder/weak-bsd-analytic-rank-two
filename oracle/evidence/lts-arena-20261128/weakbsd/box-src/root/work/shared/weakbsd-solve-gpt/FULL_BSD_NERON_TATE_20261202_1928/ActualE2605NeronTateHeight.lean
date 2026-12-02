import CanonicalHeightQuad
/-! True actual Néron–Tate canonical height of all native j1728
elliptic points via limit 4^-n h([2^n]P); NO assumed canonical height,
NO proxy polynomial map. Exact 2-division quadratic scaling, and
uniform bounded difference from genuine projective Weil height. -/
namespace FullBSDNT
open Height WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
open FullBSDHeight FullBSDDiagonal
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
  [Height.AdmissibleAbsValues K]

noncomputable def pointDouble (b:K) :
  (curve b).toAffine.Point → (curve b).toAffine.Point := fun P => P+P

theorem true_short_height_zero (b:K) :
  shortNaiveHeight b (0:(curve b).toAffine.Point)=0 := by
  change Height.logHeight ![(1:K),0]=0
  rw [Height.logHeight_swap]
  have hh : Height.logHeight ![(0:K),1] = Height.logHeight ![(1:K)] :=
    Height.logHeight_cons_zero (![1]:Fin 1→K)
  rw [hh]
  exact Height.logHeight_eq_zero_of_subsingleton _

theorem true_short_height_double_error (b:K)(hb:b≠0) :
 ∃ C:ℝ,∀P:(curve b).toAffine.Point,
  |shortNaiveHeight b (pointDouble b P)-4*shortNaiveHeight b P|≤C := by
 obtain ⟨C,hC⟩:=true_short_ALL_elliptic_point_height_approximate_parallelogram b hb
 refine ⟨C,?_⟩
 intro P
 have hh:=hC P P
 unfold pointDouble
 rw [sub_self,true_short_height_zero] at hh
 convert hh using 1 <;> ring

noncomputable def trueNTConstant (b:K)(hb:b≠0) : ℝ :=
  (true_short_height_double_error b hb).choose

private theorem trueNTConstant_bound (b:K)(hb:b≠0)
 (P:(curve b).toAffine.Point) :
 |shortNaiveHeight b (pointDouble b P)-4*shortNaiveHeight b P|≤
   trueNTConstant b hb :=
  (true_short_height_double_error b hb).choose_spec P

noncomputable def trueNeronTateHeight (b:K)(hb:b≠0)
  (P:(curve b).toAffine.Point) : ℝ :=
  canonicalHeight4 (pointDouble b) (shortNaiveHeight b)
    (trueNTConstant b hb) (trueNTConstant_bound b hb) P

theorem trueNeronTateHeight_limit (b:K)(hb:b≠0)
  (P:(curve b).toAffine.Point) :
  Filter.Tendsto
    (fun n:ℕ => shortNaiveHeight b (((pointDouble b)^[n]) P)/(4:ℝ)^n)
    Filter.atTop (nhds (trueNeronTateHeight b hb P)) :=
  canonicalHeight4_tendsto (pointDouble b) (shortNaiveHeight b)
    (trueNTConstant b hb) (trueNTConstant_bound b hb) P

theorem trueNeronTateHeight_doubling (b:K)(hb:b≠0)
  (P:(curve b).toAffine.Point) :
  trueNeronTateHeight b hb (P+P)=4*trueNeronTateHeight b hb P :=
  canonicalHeight4_doubling (pointDouble b) (shortNaiveHeight b)
    (trueNTConstant b hb) (trueNTConstant_bound b hb) P

theorem trueNeronTateHeight_bounded_vs_naive (b:K)(hb:b≠0)
  (P:(curve b).toAffine.Point) :
  |trueNeronTateHeight b hb P-shortNaiveHeight b P| ≤
     trueNTConstant b hb/3 :=
  canonicalHeight4_bounded_error (pointDouble b) (shortNaiveHeight b)
    (trueNTConstant b hb) (trueNTConstant_bound b hb) P

#print axioms true_short_height_zero
#print axioms true_short_height_double_error
#print axioms trueNeronTateHeight_limit
#print axioms trueNeronTateHeight_doubling
#print axioms trueNeronTateHeight_bounded_vs_naive
end
end FullBSDNT
