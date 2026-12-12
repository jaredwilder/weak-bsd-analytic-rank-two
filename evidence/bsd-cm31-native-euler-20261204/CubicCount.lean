import Quartic
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse
namespace BSDPure
open scoped BigOperators
open WeierstrassCurve
noncomputable section
set_option maxHeartbeats 6000000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F] (a b:F)
variable [Fact (∀ r:F,r^2 ≠ a+b*r)] [Fintype (K a b)] [DecidableEq (K a b)]

def qc : MulChar (K a b) ℂ := (quadraticChar (K a b)).ringHomComp (Int.castRingHom ℂ)

theorem qc_apply (x:K a b) : qc a b x = (quadraticChar (K a b) x:ℂ) := rfl

theorem qc_sq : qc a b ^ 2 = 1 := by
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply_coe,MulChar.one_apply_coe,qc_apply,←Int.cast_pow,
    quadraticChar_sq_one (Units.ne_zero u),Int.cast_one]

theorem qc_nontriv (hchar:ringChar (K a b)≠2) : qc a b≠1 := by
  obtain ⟨x,hx⟩:=quadraticChar_exists_neg_one' (F:=K a b) hchar
  intro h
  have he := DFunLike.congr_fun h (x:K a b)
  rw [qc_apply,hx,MulChar.one_apply_coe] at he
  norm_num at he

theorem sum_square_fibers (χ:MulChar (K a b) ℂ) (hχ:χ^2=qc a b)
    (hchar:ringChar (K a b)≠2) :
    (∑ x:K a b,qc a b x * qc a b (1-x^2)) =
      jacobiSum χ (qc a b) + jacobiSum (χ * qc a b) (qc a b) := by
  classical
  have he (x:K a b) : qc a b x = χ (x^2) := by
    rw [←hχ,MulChar.pow_apply' _ (by decide : (2:ℕ)≠0),map_pow]
  conv_lhs => arg 2; ext x; rw [he x]
  -- Sum on the fibers of the square map.
  calc
    (∑ x:K a b,χ (x^2)*qc a b (1-x^2)) =
        ∑ t:K a b, ∑ x ∈ Finset.univ.filter (fun x:K a b=>x^2=t),
          χ (x^2)*qc a b (1-x^2) :=
      (Finset.sum_fiberwise Finset.univ (fun x:K a b=>x^2)
        (fun x=>χ (x^2)*qc a b (1-x^2))).symm
    _ = ∑ t:K a b, (qc a b t + 1)*(χ t * qc a b (1-t)) := by
      apply Finset.sum_congr rfl
      intro t ht
      have hh : ∑ x ∈ Finset.univ.filter (fun x:K a b=>x^2=t),
          χ (x^2)*qc a b (1-x^2) =
          ∑ x ∈ Finset.univ.filter (fun x:K a b=>x^2=t), χ t*qc a b (1-t) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      rw [hh,Finset.sum_const,nsmul_eq_mul]
      congr 1
      have hc := quadraticChar_card_sqrts hchar t
      have heq : (Finset.univ.filter (fun x:K a b=>x^2=t)) = {x:K a b|x^2=t}.toFinset := by ext x; simp
      rw [heq,qc_apply]
      exact_mod_cast hc
    _ = _ := by
      unfold jacobiSum
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      rw [MulChar.mul_apply]
      ring

theorem cubic_sum_complex (hchar:ringChar (K a b)≠2)
    (h4:4 ∣ Fintype.card F+1) (ψ:AddChar F ℂ) (hψ:ψ≠1)
    (n:F) (hn:n≠0) :
    (∑ x:K a b, qc a b (x^3-(⟨n,0⟩:K a b)^2*x)) = 2*(Fintype.card F:ℂ) := by
  obtain ⟨χ,horder⟩:=quartic_exists a b h4
  have hχ4:χ^4=1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [horder])
  have hχ:χ≠1 := by intro h; rw [h,orderOf_one] at horder; omega
  have hχ2:χ^2≠1 := by
    intro h
    have hh:=orderOf_dvd_of_pow_eq_one h
    rw [horder] at hh
    omega
  have hχ3:χ^3≠1 := by
    intro h
    have hh:=orderOf_dvd_of_pow_eq_one h
    rw [horder] at hh
    omega
  have hsq:χ^2=qc a b := quadratic_unique _ _
      (by rw [←pow_mul]; exact hχ4) (qc_sq a b) hχ2 (qc_nontriv a b hchar)
  have hc:=quartic_trivial_base a b χ hχ4 h4
  have hq:∀ x:F,x≠0→qc a b (⟨x,0⟩:K a b)=1 := by
    intro x hx
    rw [←hsq,MulChar.pow_apply' _ (by decide:(2:ℕ)≠0),hc x hx,one_pow]
  have hχq:χ*qc a b≠1 := by rw [←hsq,←pow_succ']; exact hχ3
  have hχqq:(χ*qc a b)*qc a b≠1 := by
    rw [mul_assoc,←pow_two,qc_sq,mul_one]; exact hχ
  have hbase:∀ x:F,x≠0→(χ*qc a b) (⟨x,0⟩:K a b)=1 := by
    intro x hx
    rw [MulChar.mul_apply,hc x hx,hq x hx,mul_one]
  have hJ1:=pure_jacobi a b χ (qc a b) hc hq hχ (qc_nontriv a b hchar) hχq ψ hψ
  have hJ2:=pure_jacobi a b (χ*qc a b) (qc a b) hbase hq hχq
      (qc_nontriv a b hchar) hχqq ψ hψ
  let z:K a b := ⟨n,0⟩
  have hz:z≠0 := by intro he; exact hn (congrArg QuadraticAlgebra.re he)
  have hzq:qc a b z=1 := hq n hn
  have hneg:qc a b (-1)=1 := by
    have h := hq (-1) (by exact neg_ne_zero.mpr one_ne_zero)
    convert h using 1
    congr 1
    apply QuadraticAlgebra.ext
    · rfl
    · change -(0:F)=0; exact neg_zero
  calc
    _ = ∑ x:K a b,qc a b ((z*x)^3-z^2*(z*x)) :=
      (Fintype.sum_bijective (fun x=>z*x) (Equiv.mulLeft₀ z hz).bijective _ _ (fun x=>rfl)).symm
    _ = ∑ x:K a b,qc a b x * qc a b (1-x^2) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [show (z*x)^3-z^2*(z*x)=z^3*x*(-1)*(1-x^2) by ring,
        map_mul,map_mul,map_mul,map_pow,hzq,hneg,one_pow,one_mul,mul_one]
    _ = _ := by rw [sum_square_fibers a b χ hsq hchar,hJ1,hJ2]; ring

#print axioms qc_sq
#print axioms qc_nontriv
#print axioms sum_square_fibers
#print axioms cubic_sum_complex
end
end BSDPure
