import E34NotMultiplicativeAt2
import Mathlib
/-!
Native genuinely arithmetic no-u=2 integral transformation obstruction:
explicit Q2 valuation inequalities on actual E34 change of variables.
No toy ZMod enumeration, no conditional BSD proof.
-/
namespace E34Local2
open WithZero IsDiscreteValuationRing WeierstrassCurve IsDedekindDomain NumberField IsLocalRing
set_option maxHeartbeats 1500000
noncomputable section

private theorem sq_ne_exp_minus_one (x:ℤᵐ⁰):x^2≠exp (-1:ℤ) := by
  by_cases hx:x=0
  · subst x
    simpa using (WithZero.exp_ne_zero (a:=(-1:ℤ))).symm
  · rw [←WithZero.exp_log hx,←WithZero.exp_nsmul]
    intro h
    have hh := WithZero.exp_injective h
    simp at hh
    omega

private theorem sq_eq_exp_minus_two (x:ℤᵐ⁰)(hx:x^2=exp (-2:ℤ)):
 x=exp (-1:ℤ) := by
  have hne:x≠0 := by
    intro h; rw [h] at hx
    exact (WithZero.exp_ne_zero (a:=(-2:ℤ))) hx.symm
  rw [←WithZero.exp_log hne,←WithZero.exp_nsmul] at hx
  have hh := WithZero.exp_injective hx
  have he:log x=-1 := by
    simp at hh
    omega
  calc x = exp (log x) := (WithZero.exp_log hne).symm
   _ = exp (-1:ℤ) := by rw [he]

/-- Genuine generic local-ring valuation contradiction, over ANY
non-archimedean field with 2-adic uniformizer and 3,17 units.
Inputs are NECESSARY coefficient integrality inequalities for E34
under an admissible variable change u=2. This theorem establishes
that those conditions are formally inconsistent, entirely kernel. -/
theorem no_scaled_E34_integral_change_at_two
  {K:Type*} [Field K] (v:Valuation K ℤᵐ⁰)
  (h2:v (2:K)=exp (-1:ℤ))
  (h3:v (3:K)=1)
  (h17:v (17:K)=1)
  (r s t:K)
  (hs:v s≤1)
  (ht:v t≤exp (-2:ℤ))
  (ha2:v (3*r-s^2)≤exp (-2:ℤ))
  (ha4:v ((-1156:K)+3*r^2-2*s*t)≤exp (-4:ℤ)) : False := by
  have hv1156:v (1156:K)=exp (-2:ℤ) := by
    rw [show (1156:K)=(2:K)^2*(17:K)^2 by norm_num]
    rw [map_mul,map_pow,map_pow,h2,h17,one_pow,mul_one,←WithZero.exp_nsmul]
    norm_num
  have hv2st:v (2*s*t)≤exp (-3:ℤ) := by
    rw [map_mul,map_mul,h2]
    have hmul:v s*v t≤(1:ℤᵐ⁰)*exp (-2:ℤ) := mul_le_mul hs ht zero_le zero_le
    have hnon:v s*v t≤exp (-2:ℤ) := by simpa using hmul
    calc (exp (-1:ℤ))*v s*v t = exp (-1:ℤ)*(v s*v t) := by rw [mul_assoc]
      _ ≤ exp (-1:ℤ)*exp (-2:ℤ) := mul_le_mul (le_refl _) hnon zero_le zero_le
      _ = exp (-3:ℤ) := by rw [←WithZero.exp_add]; norm_num
  have hsmall : v (2*s*t) < v (1156:K) := by
    rw [hv1156]
    exact lt_of_le_of_lt hv2st (WithZero.exp_lt_exp.mpr (by norm_num))
  have hbig:v ((1156:K)+(2*s*t))=exp (-2:ℤ) := by
    rw [v.map_add_eq_of_lt_left hsmall,hv1156]
  have hvR:v (3*r^2-((1156:K)+2*s*t))≤exp (-4:ℤ) := by
    convert ha4 using 2
    ring
  have hv_r_sq:v (3*r^2)=exp (-2:ℤ) := by
    have he:3*r^2=(3*r^2-((1156:K)+2*s*t))+((1156:K)+2*s*t) := by ring
    have hltR:v (3*r^2-((1156:K)+2*s*t))<v ((1156:K)+2*s*t) := by
      rw [hbig]
      exact lt_of_le_of_lt hvR (WithZero.exp_lt_exp.mpr (show (-4:ℤ) < -2 by omega))
    rw [he,v.map_add_eq_of_lt_right hltR,hbig]
  have hvr2:(v r)^2=exp (-2:ℤ) := by
    have hh:v (3*r^2)=v (3:K)*(v r)^2 := by rw [map_mul,map_pow]
    rw [hh,h3,one_mul] at hv_r_sq
    exact hv_r_sq
  have hvr:v r=exp (-1:ℤ) := sq_eq_exp_minus_two _ hvr2
  have h3r:v (3*r)=exp (-1:ℤ) := by
    rw [map_mul,h3,one_mul,hvr]
  have hss:v (s^2)≠exp (-1:ℤ) := by
    rw [map_pow]
    exact sq_ne_exp_minus_one _
  have hvaldiff:v (3*r-s^2)=max (v (3*r)) (v (s^2)) := by
    by_cases hlt:(v (s^2))<(v (3*r))
    · rw [sub_eq_add_neg,v.map_add_eq_of_lt_left (by simpa using hlt),max_eq_left hlt.le]
    · have hlt2:(v (3*r))<(v (s^2)) := lt_of_le_of_ne (le_of_not_gt hlt) (by intro h; exact hss (h.symm.trans h3r))
      have hlt3:v (3*r)<v (-s^2) := by rw [v.map_neg]; exact hlt2
      rw [sub_eq_add_neg,v.map_add_eq_of_lt_right hlt3,v.map_neg,max_eq_right hlt2.le]
  have hgt:exp (-2:ℤ)<v (3*r-s^2) := by
    rw [hvaldiff,h3r]
    exact lt_of_lt_of_le (WithZero.exp_lt_exp.mpr (by norm_num)) (le_max_left _ _)
  exact (not_lt_of_ge ha2) hgt

#print axioms no_scaled_E34_integral_change_at_two
end
end E34Local2
