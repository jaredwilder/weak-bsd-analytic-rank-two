import ActualDivisibility
import E2605Descent
/-! Explicit halving on the full-two-torsion congruent-number model over
an algebraically closed characteristic-zero field. No analytic hypothesis. -/
namespace GPT62Night
open WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 10000000
theorem halving_coordinates {K:Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (a x y:K) (ha:a≠0) (h:y^2=x^3-a^2*x) :
    ∃ U V m:K, V≠0 ∧ V^2=U^3-a^2*U ∧
      3*U^2-a^2=2*V*m ∧ m^2-2*U=x ∧ m*(U-x)-V=y := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq x (n:=2) (by decide)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (x-a) (n:=2) (by decide)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (x+a) (n:=2) (by decide)
  have he : (r*s*t)^2=y^2 := by rw [mul_pow,mul_pow,hr,hs,ht,h]; ring
  have hex : ∃ t:K, t^2=x+a ∧ r*s*t= -y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact ⟨-t,by simpa using ht,by rw [mul_neg,he]⟩
    · exact ⟨t,ht,he⟩
  obtain ⟨t,ht,hT⟩ := hex
  let S := r+s+t
  let q := r*s+s*t+t*r
  let T := r*s*t
  have hS : S^2=3*x+2*q := by
    unfold S q
    linear_combination hr+hs+ht
  have hq : q^2=3*x^2-a^2+2*S*T := by
    unfold q S T
    calc
      _ = r^2*s^2+s^2*t^2+t^2*r^2+2*(r+s+t)*(r*s*t) := by ring
      _ = _ := by rw [hr,hs,ht]; ring
  have hT2 : T^2=x^3-a^2*x := by rw [show T= -y from hT,neg_pow]; norm_num; exact h
  have hrs:r+s≠0 := by
    intro h0
    have hh : r = -s := eq_neg_of_add_eq_zero_left h0
    have hh2 : r^2=s^2 := by rw [hh]; ring
    rw [hr,hs] at hh2
    exact ha (by linear_combination hh2)
  have hst:s+t≠0 := by
    intro h0
    have hh : s = -t := eq_neg_of_add_eq_zero_left h0
    have hh2 : s^2=t^2 := by rw [hh]; ring
    rw [hs,ht] at hh2
    exact ha (by linear_combination -hh2/2)
  have htr:t+r≠0 := by
    intro h0
    have hh : t = -r := eq_neg_of_add_eq_zero_left h0
    have hh2 : t^2=r^2 := by rw [hh]; ring
    rw [ht,hr] at hh2
    exact ha (by linear_combination hh2)
  refine ⟨x+q,T-S*q,-S,?_,?_,?_,?_,?_⟩
  · have hh : T-S*q= -(r+s)*(s+t)*(t+r) := by unfold T S q; ring
    rw [hh]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hrs) hst) htr
  · linear_combination hT2 + q*hq + q^2*hS
  · linear_combination -hq - 2*q*hS
  · linear_combination hS
  · change -S*(x+q-x)-(T-S*q)=y
    have he : T= -y := hT
    linear_combination -he

theorem congruent_algclosed_halving {K:Type*} [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K]
    (a:K) (ha:a≠0) (E:WeierstrassCurve K)
    (hE:E=⟨0,0,0,-a^2,0⟩) (P:E.toAffine.Point) : ∃ Q:E.toAffine.Point, 2 • Q=P := by
  classical
  haveI : E.IsElliptic := by
    rw [hE]
    constructor
    apply isUnit_iff_ne_zero.mpr
    simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈,ha]
  cases P with
  | zero => exact ⟨0,by change 2 • (0:E.toAffine.Point) = 0; simp⟩
  | some x y h =>
    have hy : y^2=x^3-a^2*x := by
      have hh := (E.toAffine.equation_iff x y).mp h.1
      rw [hE] at hh
      simpa [sub_eq_add_neg] using hh
    obtain ⟨U,V,m,hV,hUV,hm,hx,hy⟩ := halving_coordinates a x y ha hy
    have hQ : E.toAffine.Nonsingular U V := by
      apply equation_iff_nonsingular.mp
      apply (E.toAffine.equation_iff _ _).mpr
      rw [hE]
      simpa [sub_eq_add_neg] using hUV
    have hn : V≠ E.toAffine.negY U V := by
      rw [hE]
      simp [WeierstrassCurve.Affine.negY]
      intro he
      apply hV
      linear_combination he/2
    have hsl : E.toAffine.slope U U V V=m := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hn,hE]
      simp [WeierstrassCurve.Affine.negY]
      apply (div_eq_iff (show V+V≠0 by intro h0;apply hV;linear_combination h0/2)).mpr
      linear_combination hm
    refine ⟨.some U V hQ,?_⟩
    rw [two_nsmul,Point.add_of_Y_ne hn,Point.some.injEq,hsl]
    constructor
    · unfold WeierstrassCurve.Affine.addX
      rw [hE]
      simp
      linear_combination hx
    · unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negAddY WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.addX
      rw [hE]
      simp
      linear_combination hy - m*hx

#print axioms halving_coordinates
#print axioms congruent_algclosed_halving
end GPT62Night
