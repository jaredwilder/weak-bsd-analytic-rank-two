import ShortPointGraph
/-! Every actual group addition has a polynomial-graph witness. -/
namespace GPT62Null
open WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 10000000
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
theorem add_complete (a : K) (P Q : (short a).toAffine.Point) :
    ∃ (t : Bool) (m i : K), valid (equations a (flag a P) (flag a Q)
      (flag a (P+Q)) t (coords a P) (coords a Q) (coords a (P+Q)) m i) := by
  cases P with
  | zero =>
    rw [show (Point.zero : (short a).toAffine.Point) = 0 by rfl,zero_add]
    refine ⟨false,0,0,?_⟩
    simp [flag,equations]
  | some x y h =>
    cases Q with
    | zero =>
      rw [show (Point.zero : (short a).toAffine.Point) = 0 by rfl,add_zero]
      exact ⟨false,0,0,by simp [flag,equations]⟩
    | some u v hv =>
      by_cases hx : x=u
      · by_cases hy : y=-v
        · have hh : y=(short a).toAffine.negY u v := by simpa [short,negY] using hy
          rw [Point.add_of_Y_eq hx hh]
          exact ⟨false,0,0,by simp [flag,coords,equations,hx,hy]⟩
        · have he : y=v := by
            have h1 := coords_eqn a (Point.some x y h)
            have h2 := coords_eqn a (Point.some u v hv)
            simp only [coords,eqn] at h1 h2
            rw [hx] at h1
            have hs : y^2=v^2 := by linear_combination h1-h2
            exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right hy
          have hn : y≠(short a).toAffine.negY u v := by simpa [short,negY] using hy
          have hd : (2:K)*y≠0 := by
            intro hh
            have hy0 : y=0 := by linear_combination hh/2
            exact hy (by rw [← he,hy0,neg_zero])
          let m := (short a).toAffine.slope x u y v
          have hm : 2*y*m=3*x^2-a^2 := by
            unfold m
            rw [slope_of_Y_ne hx hn]
            simp [short,negY]
            rw [show y+y=2*y by ring]
            field_simp [hd,show y≠0 by exact fun hh => hd (by simp [hh])] <;> ring
          rw [Point.add_of_Y_ne hn]
          refine ⟨true,m,(2*y)⁻¹,?_⟩
          simp only [flag,coords,equations,Bool.false_eq_true,if_false,if_true,
            valid_append,valid_cons,valid_nil,and_true]
          change (x-u=0 ∧ y-v=0 ∧ 2*y*(2*y)⁻¹-1=0 ∧ 2*y*m-(3*x^2-a^2)=0) ∧ _
          refine ⟨⟨sub_eq_zero.mpr hx,sub_eq_zero.mpr he,?_,sub_eq_zero.mpr hm⟩,?_⟩
          · rw [mul_inv_cancel₀ hd,sub_self]
          · simp [addX,addY,negAddY,negY,short,m]
            <;> ring
      · let m := (short a).toAffine.slope x u y v
        have hm : (x-u)*m=y-v := by
          unfold m
          rw [slope_of_X_ne hx]
          field_simp [sub_ne_zero.mpr hx]
        rw [Point.add_of_X_ne hx]
        refine ⟨false,m,(x-u)⁻¹,?_⟩
        simp only [flag,coords,equations,Bool.false_eq_true,if_false,if_true,
          valid_append,valid_cons,valid_nil,and_true]
        change ((x-u)*(x-u)⁻¹-1=0 ∧ (x-u)*m-(y-v)=0) ∧ _
        refine ⟨⟨?_,sub_eq_zero.mpr hm⟩,?_⟩
        · rw [mul_inv_cancel₀ (sub_ne_zero.mpr hx),sub_self]
        · simp [addX,addY,negAddY,negY,short,m]
          <;> ring
#print axioms add_complete
end GPT62Null
