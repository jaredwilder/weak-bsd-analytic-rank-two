import DuplicationHeight
/-! Explicit all-point height distortion on actual congruent-number curves. -/
namespace FearlessHeight
open Height WeierstrassCurve.Affine FearlessSquarefreeAnalytic
set_option maxHeartbeats 10000000

theorem K_log_bound (n:ℕ) (hn:0<n) : 4*Real.log (n:ℝ)≤Real.log (K n) := by
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by positivity
  unfold K
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hn0.ne'),Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_nonneg hn1,Real.log_nonneg (by norm_num : (1:ℝ)≤64)]

theorem point_duplication_height (n:ℕ) (hn:0<n) [(W n).IsElliptic]
    (P:(W n).toAffine.Point) :
    |(2 • P).mwHeight-4*P.mwHeight|≤Real.log (K n) := by
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hK0 : 0≤Real.log (K n) := (mul_nonneg (by norm_num) (Real.log_nonneg hn1)).trans (K_log_bound n hn)
  have hz : (0:(W n).toAffine.Point).mwHeight=0 := by rw [Point.mwHeight_eq_logHeight₁,Point.xRep_zero]; simp
  rw [two_nsmul]
  match P with
  | 0 => simpa [hz] using hK0
  | .some x y h =>
    let P' : (W n).toAffine.Point := .some x y h
    have hP : P'.mwHeight=logHeight₁ x := by rw [Point.mwHeight_eq_logHeight₁]; rfl
    change |(P'+P').mwHeight-4*P'.mwHeight|≤_
    by_cases hy:y=(W n).toAffine.negY x y
    · have hy0 : y=0 := by
        simp [WeierstrassCurve.Affine.negY,FearlessSquarefreeCoeff.EnQ] at hy
        linarith
      have he := ((W n).toAffine.equation_iff x y).mp h.1
      simp [FearlessSquarefreeCoeff.EnQ,hy0] at he
      have hh : x*(x-(n:ℚ))*(x+(n:ℚ))=0 := by linear_combination -he
      have hcases : x=0 ∨ x=(n:ℚ) ∨ x=-(n:ℚ) := by
        rcases mul_eq_zero.mp hh with h1|h1
        · rcases mul_eq_zero.mp h1 with h2|h2
          · exact Or.inl h2
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1))
      haveI : NeZero n := ⟨hn.ne'⟩
      have hheight : logHeight₁ x≤Real.log (n:ℝ) := by
        rcases hcases with h0|h1|h2
        · rw [h0]; simpa using Real.log_nonneg hn1
        · rw [h1,Rat.logHeight₁_natCast]
        · rw [h2,logHeight₁_neg,Rat.logHeight₁_natCast]
      rw [show P'+P'=0 from Point.add_self_of_Y_eq hy,hz,hP,zero_sub,abs_neg]
      have hnon : 0≤logHeight₁ x := by rw [←hP,Point.mwHeight_eq_logHeight]; exact logHeight_nonneg _
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hheight (by norm_num)).trans (K_log_bound n hn)
    · have hd := (WeierstrassCurve.Affine.den_duplication_eq_zero_iff h.1).not.mpr hy
      have hd' : 4*x*(x^2-(n:ℚ)^2)≠0 := by
        simpa [FearlessSquarefreeCoeff.EnQ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
          show 4*x*(x^2-(n:ℚ)^2)=4*x^3+2*(-2*(n:ℚ)^2)*x by ring] using hd
      have hh := Point.xRep_add_self_of_Y_ne h hy
      change (P'+P').xRep=_ at hh
      rw [Point.mwHeight_eq_logHeight₁,hh,hP]
      have hq : (x^4-(W n).b₄*x^2-2*(W n).b₆*x-(W n).b₈) /
          (4*x^3+(W n).b₂*x^2+2*(W n).b₄*x+(W n).b₆) =
          (x^2+(n:ℚ)^2)^2/(4*x*(x^2-(n:ℚ)^2)) := by
        simp [FearlessSquarefreeCoeff.EnQ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
          WeierstrassCurve.b₆,WeierstrassCurve.b₈]
        ring
      change |logHeight₁ ((x^4-(W n).b₄*x^2-2*(W n).b₆*x-(W n).b₈) /
        (4*x^3+(W n).b₂*x^2+2*(W n).b₄*x+(W n).b₆))-4*logHeight₁ x|≤_
      rw [hq]
      exact rational_duplication_height n hn x hd'

#print axioms point_duplication_height
end FearlessHeight
