import QuarticTrace
namespace BSDLift
open scoped BigOperators
open WeierstrassCurve
noncomputable section
set_option maxHeartbeats 6000000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]

theorem S_zero_of_three (h3:Fintype.card F%4=3) (n:F) : S n=0 := by
  have hn : qc F (-1)=-1 := by
    rw [qc_apply,quadraticChar_neg_one_iff_not_isSquare.mpr (fun h => (FiniteField.isSquare_neg_one_iff.mp h) h3)]
    norm_num
  have he : S n = -S n := by
    unfold S
    calc
      _ = ∑ x:F,qc F ((-x)^3-n^2*(-x)) :=
        (Fintype.sum_equiv (Equiv.neg F) _ _ (fun x=>rfl)).symm
      _ = -∑ x:F,qc F (x^3-n^2*x) := by
        rw [←Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        rw [show (-x)^3-n^2*(-x)=(-1)*(x^3-n^2*x) by ring,map_mul,hn,neg_one_mul]
  linear_combination (1/2:ℂ)*he

variable (d:F) [Fact (∀ r:F,r^2 ≠ d+0*r)] [Fintype (K d)] [DecidableEq (K d)]

theorem trace_all (hF:ringChar F≠2) (hK:ringChar (K d)≠2) (h2:(2:F)≠0)
    (hd:¬IsSquare d) (n:F) (hn:n≠0) :
    S (⟨n,0⟩:K d)=2*(Fintype.card F:ℂ)-S n^2 := by
  have ho:=FiniteField.odd_card_of_char_ne_two hF
  by_cases h3:Fintype.card F%4=3
  · have h4:4∣Fintype.card F+1 := by omega
    let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
    have hψ:ψ≠1 := by
      have hh := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
      simpa only [AddChar.mulShift_one] using hh (show (1:F)≠0 from one_ne_zero)
    have h := BSDPure.cubic_sum_complex d 0 hK h4 ψ hψ n hn
    rw [S_zero_of_three h3 n,zero_pow (by decide:(2:ℕ)≠0),sub_zero]
    exact h
  · have h4:4∣Fintype.card F-1 := by omega
    exact trace_split_case d hF hK h2 hd h4 n hn

def curve {L:Type*} [Field L] (n:L) : WeierstrassCurve L := ⟨0,0,0,-n^2,0⟩

theorem curve_disc {L:Type*} [Field L] (n:L) : (curve n).Δ=64*n^6 := by
  simp [curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

theorem curve_count (hF:ringChar F≠2) (h2:(2:F)≠0) (n:F) (hn:n≠0) :
    (Nat.card (curve n).toAffine.Point:ℂ) = (Fintype.card F:ℂ)+1+S n := by
  have h64:(64:F)≠0 := by
    rw [show (64:F)=(2:F)^6 by norm_num]
    exact pow_ne_zero _ h2
  letI : (curve n).IsElliptic := ⟨by rw [curve_disc]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero h64 (pow_ne_zero _ hn))⟩
  have hc := natCard_point_eq hF (curve n)
  have hb2 : (curve n).b₂ / 4 = 0 := by simp [curve,WeierstrassCurve.b₂]
  have hb4 : (curve n).b₄ / 2 = -n^2 := by
    simp [curve,WeierstrassCurve.b₄]
    field_simp [h2]
  have hb6 : (curve n).b₆ / 4 = 0 := by simp [curve,WeierstrassCurve.b₆]
  rw [hb2,hb4,hb6] at hc
  unfold cubicCharSum at hc
  simp_rw [eval_cubicPoly,zero_mul,add_zero,neg_mul,←sub_eq_add_neg] at hc
  unfold S
  simp_rw [qc_apply]
  exact_mod_cast hc

theorem quadratic_point_count (hF:ringChar F≠2) (hK:ringChar (K d)≠2)
    (h2:(2:F)≠0) (h2K:(2:K d)≠0) (hd:¬IsSquare d) (n:F) (hn:n≠0) :
    (Nat.card (curve (⟨n,0⟩:K d)).toAffine.Point:ℤ) =
      (Fintype.card F+1:ℤ)^2 -
        ((Fintype.card F:ℤ)+1-(Nat.card (curve n).toAffine.Point:ℤ))^2 := by
  have hnK:(⟨n,0⟩:K d)≠0 := by intro h; exact hn (congrArg QuadraticAlgebra.re h)
  have h1:=curve_count hF h2 n hn
  have h2c:=curve_count hK h2K (⟨n,0⟩:K d) hnK
  rw [trace_all d hF hK h2 hd n hn,BSDPure.card_quad d 0] at h2c
  have hs : S n = (Nat.card (curve n).toAffine.Point:ℂ)-(Fintype.card F:ℂ)-1 := by linear_combination -h1
  rw [hs] at h2c
  push_cast at h2c
  exact_mod_cast (show (Nat.card (curve (⟨n,0⟩:K d)).toAffine.Point:ℂ) =
      ((Fintype.card F:ℂ)+1)^2 -
        ((Fintype.card F:ℂ)+1-(Nat.card (curve n).toAffine.Point:ℂ))^2 by linear_combination h2c)

#print axioms trace_all
#print axioms curve_count
#print axioms quadratic_point_count
end
end BSDLift
