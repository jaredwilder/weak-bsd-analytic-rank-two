import CubicCount
namespace BSDPure
open WeierstrassCurve
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5000000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F] (a b:F)
variable [Fact (∀ r:F,r^2 ≠ a+b*r)] [Fintype (K a b)] [DecidableEq (K a b)]

def cm (n:K a b) : WeierstrassCurve (K a b) := ⟨0,0,0,-n^2,0⟩

theorem cm_discr (n:K a b) : (cm a b n).Δ=64*n^6 := by
  simp [cm,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

theorem cm_count (hchar:ringChar (K a b)≠2) (h2:(2:K a b)≠0)
    (h4:4 ∣ Fintype.card F+1) (ψ:AddChar F ℂ) (hψ:ψ≠1)
    (n:F) (hn:n≠0) :
    Nat.card (cm a b ⟨n,0⟩).toAffine.Point = (Fintype.card F+1)^2 := by
  let z:K a b:=⟨n,0⟩
  have hz:z≠0 := by intro he; exact hn (congrArg QuadraticAlgebra.re he)
  have h64:(64:K a b)≠0 := by
    rw [show (64:K a b)=(2:K a b)^6 by norm_num]
    exact pow_ne_zero _ h2
  letI : (cm a b z).IsElliptic := ⟨by rw [cm_discr]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero h64 (pow_ne_zero _ hz))⟩
  have hc := natCard_point_eq hchar (cm a b z)
  have hsum : (∑ x:K a b, quadraticChar (K a b) (x^3-z^2*x)) = 2*(Fintype.card F:ℤ) := by
    have hh := cubic_sum_complex a b hchar h4 ψ hψ n hn
    simp_rw [qc_apply] at hh
    exact_mod_cast hh
  have hb2 : (cm a b z).b₂ / 4 = 0 := by simp [cm,WeierstrassCurve.b₂]
  have hb4 : (cm a b z).b₄ / 2 = -z^2 := by
    simp [cm,WeierstrassCurve.b₄]
    field_simp [h2]
  have hb6 : (cm a b z).b₆ / 4 = 0 := by simp [cm,WeierstrassCurve.b₆]
  rw [hb2,hb4,hb6] at hc
  unfold cubicCharSum at hc
  simp_rw [eval_cubicPoly,zero_mul,add_zero,neg_mul,←sub_eq_add_neg] at hc
  rw [hsum,card_quad a b] at hc
  change (Nat.card (cm a b z).toAffine.Point:ℤ) = _ at hc
  exact_mod_cast (show (Nat.card (cm a b z).toAffine.Point:ℤ) = ((Fintype.card F+1:ℕ):ℤ)^2 by
    push_cast; push_cast at hc; nlinarith)

#print axioms cm_count
end
end BSDPure
