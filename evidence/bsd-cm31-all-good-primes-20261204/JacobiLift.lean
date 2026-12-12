import NativeLocal
/-! Quadratic Jacobi-sum lifting by exact complementary square fibres. -/
namespace BSDLift
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5000000
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def cq (x:F) : ℂ := (quadraticChar F x : ℂ)

theorem weighted_squares (hchar:ringChar F≠2) (f:F→ℂ) :
    (∑ x:F,f (x^2)) = ∑ t:F,(cq t+1)*f t := by
  classical
  calc
    _ = ∑ t:F, ∑ x ∈ Finset.univ.filter (fun x:F=>x^2=t), f (x^2) :=
      (Finset.sum_fiberwise Finset.univ (fun x:F=>x^2) (fun x=>f (x^2))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      have hh : ∑ x ∈ Finset.univ.filter (fun x:F=>x^2=t),f (x^2) =
          ∑ x ∈ Finset.univ.filter (fun x:F=>x^2=t),f t := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      rw [hh,Finset.sum_const,nsmul_eq_mul]
      congr 1
      have he : (Finset.univ.filter (fun x:F=>x^2=t)) = {x:F|x^2=t}.toFinset := by ext x; simp
      rw [he,cq]
      exact_mod_cast quadraticChar_card_sqrts hchar t

theorem complementary (hchar:ringChar F≠2) (d:F) (hd:¬IsSquare d) (f:F→ℂ) :
    (∑ x:F,f (x^2))+(∑ x:F,f (d*x^2))=2*∑ t:F,f t := by
  classical
  have hd0:d≠0 := by intro h; apply hd; rw [h]; exact ⟨0,by simp⟩
  have hc : quadraticChar F d = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hd
  rw [weighted_squares hchar f, weighted_squares hchar (fun t=>f (d*t))]
  have hh : (∑ t:F,(cq t+1)*f (d*t)) = ∑ t:F,(-cq t+1)*f t := by
    refine Fintype.sum_bijective (fun t=>d*t) (Equiv.mulLeft₀ d hd0).bijective _ _ ?_
    intro t
    have he : cq (d*t) = -cq t := by
      simp [cq,map_mul,hc]
    rw [he,neg_neg]
  rw [hh,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  ring

def splitPair (h2:(2:F)≠0) : F×F ≃ F×F where
  toFun z := (z.1+z.2,z.1-z.2)
  invFun z := ((z.1+z.2)/2,(z.1-z.2)/2)
  left_inv z := by ext <;> dsimp <;> field_simp <;> ring
  right_inv z := by ext <;> dsimp <;> field_simp <;> ring

def normPair (h2:(2:F)≠0) : F×F ≃ F×F where
  toFun z := (z.1^2-z.2,(1-z.1)^2-z.2)
  invFun z := ((1+z.1-z.2)/2,((1+z.1-z.2)/2)^2-z.1)
  left_inv z := by
    have h : (1+(z.1^2-z.2)-((1-z.1)^2-z.2))/2=z.1 := by field_simp; ring
    exact Prod.ext h (by dsimp; rw [h]; ring)
  right_inv z := by ext <;> dsimp <;> field_simp <;> ring

def normSum (d:F) (χ η:MulChar F ℂ) : ℂ :=
  ∑ u:F, ∑ v:F, χ (u^2-d*v^2)*η ((1-u)^2-d*v^2)

theorem split_sum (h2:(2:F)≠0) (χ η:MulChar F ℂ) :
    normSum 1 χ η = jacobiSum χ η ^ 2 := by
  unfold normSum jacobiSum
  rw [pow_two,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [←Fintype.sum_prod_type (fun z:F×F=>χ (z.1^2-1*z.2^2)*η ((1-z.1)^2-1*z.2^2)),
    ←Fintype.sum_prod_type (fun z:F×F=>(χ z.1*η (1-z.1))*(χ z.2*η (1-z.2)))]
  refine Fintype.sum_equiv (splitPair h2) _ _ ?_
  intro z
  change χ (z.1^2-1*z.2^2)*η ((1-z.1)^2-1*z.2^2) =
    (χ (z.1+z.2)*η (1-(z.1+z.2)))*(χ (z.1-z.2)*η (1-(z.1-z.2)))
  rw [show z.1^2-1*z.2^2=(z.1+z.2)*(z.1-z.2) by ring,
      show (1-z.1)^2-1*z.2^2=(1-(z.1+z.2))*(1-(z.1-z.2)) by ring,map_mul,map_mul]
  ring

theorem norm_sum_lift (hchar:ringChar F≠2) (h2:(2:F)≠0) (d:F) (hd:¬IsSquare d)
    (χ η:MulChar F ℂ) (hχ:χ≠1) :
    normSum d χ η = -(jacobiSum χ η)^2 := by
  have hzero : (∑ u:F, ∑ t:F, χ (u^2-t)*η ((1-u)^2-t))=0 := by
    rw [←Fintype.sum_prod_type (fun z:F×F=>χ (z.1^2-z.2)*η ((1-z.1)^2-z.2))]
    calc
      _ = ∑ z:F×F, χ z.1*η z.2 :=
        Fintype.sum_equiv (normPair h2) _ _ (fun z=>rfl)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp_rw [←Finset.mul_sum]
        rw [←Finset.sum_mul,MulChar.sum_eq_zero_of_ne_one hχ,zero_mul]
  have h := calc
    normSum 1 χ η + normSum d χ η =
        ∑ u:F, ((∑ v:F,χ (u^2-1*v^2)*η ((1-u)^2-1*v^2))+
          ∑ v:F,χ (u^2-d*v^2)*η ((1-u)^2-d*v^2)) := by
      unfold normSum
      rw [Finset.sum_add_distrib]
    _ = ∑ u:F, 2*∑ t:F,χ (u^2-t)*η ((1-u)^2-t) := by
      apply Finset.sum_congr rfl
      intro u hu
      simpa only [one_mul] using complementary hchar d hd
        (fun t=>χ (u^2-t)*η ((1-u)^2-t))
    _ = 0 := by rw [←Finset.mul_sum,hzero,mul_zero]
  rw [split_sum h2] at h
  linear_combination h

#print axioms weighted_squares
#print axioms complementary
#print axioms norm_sum_lift
end
end BSDLift
