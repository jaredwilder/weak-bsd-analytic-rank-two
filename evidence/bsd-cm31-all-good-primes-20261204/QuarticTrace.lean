import NormChar
namespace BSDLift
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6000000

variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]

def S (n:F) : ℂ := ∑ x:F,qc F (x^3-n^2*x)
def T (χ:MulChar F ℂ) : ℂ := jacobiSum χ (qc F)+jacobiSum (χ*qc F) (qc F)

theorem square_fibres (χ:MulChar F ℂ) (hχ:χ^2=qc F)
    (hchar:ringChar F≠2) :
    (∑ x:F,qc F x*qc F (1-x^2))=T χ := by
  have he (x:F) : qc F x=χ (x^2) := by
    rw [←hχ,MulChar.pow_apply' _ (by decide:(2:ℕ)≠0),map_pow]
  conv_lhs => arg 2; ext x; rw [he x]
  rw [weighted_squares hchar (fun t=>χ t*qc F (1-t))]
  unfold T jacobiSum
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [MulChar.mul_apply]
  simp only [qc_apply,cq]
  ring

theorem S_formula (χ:MulChar F ℂ) (hχ:χ^2=qc F)
    (hchar:ringChar F≠2) (n:F) (hn:n≠0) :
    S n = qc F n * qc F (-1) * T χ := by
  unfold S
  calc
    _ = ∑ x:F,qc F ((n*x)^3-n^2*(n*x)) :=
      (Fintype.sum_bijective (fun x=>n*x) (Equiv.mulLeft₀ n hn).bijective _ _ (fun x=>rfl)).symm
    _ = ∑ x:F,(qc F n * qc F (-1))*(qc F x*qc F (1-x^2)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [show (n*x)^3-n^2*(n*x)=n^3*x*(-1)*(1-x^2) by ring,
        map_mul,map_mul,map_mul,map_pow]
      have h : qc F n ^ 2 = 1 := by rw [←MulChar.pow_apply' _ (by decide:(2:ℕ)≠0),qc_sq,MulChar.one_apply (isUnit_iff_ne_zero.mpr hn)]
      rw [pow_succ,h,one_mul]
      ring
    _ = _ := by rw [←Finset.mul_sum,square_fibres χ hχ hchar]

theorem S_sq (χ:MulChar F ℂ) (hχ:χ^2=qc F) (hchar:ringChar F≠2)
    (n:F) (hn:n≠0) : S n ^ 2 = T χ ^ 2 := by
  have h (x:F) (hx:x≠0) : qc F x ^ 2 = 1 := by
    rw [←MulChar.pow_apply' _ (by decide:(2:ℕ)≠0),qc_sq,MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  rw [S_formula χ hχ hchar n hn,mul_pow,mul_pow,h n hn,h (-1) (neg_ne_zero.mpr one_ne_zero),one_mul,one_mul]

theorem quartic_data (χ:MulChar F ℂ) (horder:orderOf χ=4) (hchar:ringChar F≠2) :
    χ^2=qc F ∧ χ≠1 ∧ χ*qc F≠1 ∧ χ⁻¹=χ*qc F ∧ (qc F)⁻¹=qc F := by
  have h4:χ^4=1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [horder])
  have h1:χ≠1 := by intro h; rw [h,orderOf_one] at horder; omega
  have h2:χ^2≠1 := by intro h; have hh:=orderOf_dvd_of_pow_eq_one h; rw [horder] at hh; omega
  have h3:χ^3≠1 := by intro h; have hh:=orderOf_dvd_of_pow_eq_one h; rw [horder] at hh; omega
  have hs:χ^2=qc F := BSDPure.quadratic_unique _ _ (by rw [←pow_mul];exact h4) (qc_sq F) h2 (qc_nontriv F hchar)
  have he:χ*qc F=χ^3 := by rw [←hs,←pow_succ']
  refine ⟨hs,h1,he ▸ h3,?_,?_⟩
  · rw [he]
    apply inv_eq_of_mul_eq_one_left
    rw [←pow_succ,h4]
  · apply inv_eq_of_mul_eq_one_left
    rw [←pow_two,qc_sq]

theorem jacobi_product (χ:MulChar F ℂ) (horder:orderOf χ=4) (hchar:ringChar F≠2) :
    jacobiSum χ (qc F) * jacobiSum (χ*qc F) (qc F)=Fintype.card F := by
  obtain ⟨_,hχ,hprod,hi,hq⟩:=quartic_data χ horder hchar
  have hchar0:ringChar ℂ≠ringChar F := by
    rw [ringChar.eq_zero]
    exact Ne.symm (CharP.ringChar_ne_zero_of_finite F)
  have h := jacobiSum_mul_jacobiSum_inv hchar0 hχ (qc_nontriv F hchar) hprod
  rw [hi,hq] at h
  exact h

variable (d:F) [Fact (∀ r:F,r^2 ≠ d+0*r)] [Fintype (K d)] [DecidableEq (K d)]

theorem trace_split_case (hF:ringChar F≠2) (hK:ringChar (K d)≠2) (h2:(2:F)≠0)
    (hd:¬IsSquare d) (h4:4 ∣ Fintype.card F-1) (n:F) (hn:n≠0) :
    S (⟨n,0⟩:K d)=2*(Fintype.card F:ℂ)-S n^2 := by
  obtain ⟨χ,horder⟩:=MulChar.exists_mulChar_orderOf F h4 Complex.isPrimitiveRoot_I
  obtain ⟨hs,hχ,hχq,_,_⟩:=quartic_data χ horder hF
  have hl : (lift d χ)^2=qc (K d) := by rw [←lift_sq,hs,lift_qc d hF hK]
  have hnK:(⟨n,0⟩:K d)≠0 := by intro h;exact hn (congrArg QuadraticAlgebra.re h)
  have hq (x:F) (hx:x≠0) : qc (K d) (⟨x,0⟩:K d)=1 := by
    rw [←lift_qc d hF hK,lift_apply,show (⟨x,0⟩:K d) = algebraMap F (K d) x by rfl,QuadraticAlgebra.norm_algebraMap,map_pow,←MulChar.pow_apply' _ (by decide:(2:ℕ)≠0),qc_sq,MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  have he : (-1:K d)=⟨(-1:F),0⟩ := by
    apply QuadraticAlgebra.ext
    · rfl
    · change -(0:F)=0; exact neg_zero
  have hT : T (lift d χ) = -(jacobiSum χ (qc F))^2-(jacobiSum (χ*qc F) (qc F))^2 := by
    unfold T
    rw [←lift_qc d hF hK,←lift_mul,jacobi_lift d hF h2 hd χ (qc F) hχ,
      jacobi_lift d hF h2 hd (χ*qc F) (qc F) hχq]
    ring
  rw [S_formula (lift d χ) hl hK _ hnK,hq n hn,he,hq (-1) (neg_ne_zero.mpr one_ne_zero),one_mul,one_mul,hT,
    S_sq χ hs hF n hn]
  unfold T
  have hp:=jacobi_product χ horder hF
  linear_combination 2*hp

#print axioms square_fibres
#print axioms S_formula
#print axioms jacobi_product
#print axioms trace_split_case
end
end BSDLift
