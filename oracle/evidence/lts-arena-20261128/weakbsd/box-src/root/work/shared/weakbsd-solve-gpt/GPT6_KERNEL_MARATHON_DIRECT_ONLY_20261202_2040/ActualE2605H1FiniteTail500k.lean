import ActualE2605H1CertifiedTruncation
import FearlessMomentGrid
import FearlessTailNumeric
/-! ON THE ORIGINAL E2605 FIRST DERIVATIVE: a fully kernel-rigorous
closed rational error bound at the EXACT 500000 genuine L-function
Fourier coefficient integrals. This theorem uses NO PARI numbers,
no arbitrary numerical assumptions, and no special BSD/GZK axiom.
Its finite 500000 coefficient integral is NOT asserted equal to zero. -/
namespace ExactE2605H1Tail
open Real Set MeasureTheory FearlessSquarefreeAnalytic
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000

private theorem actual_C_simpler_lower :
 (1/2500:ℝ) ≤ FearlessExplicit2605.C := by
 have hh:=FearlessMomentGrid.scale_interval.1
 norm_num at hh ⊢
 linarith

private theorem actual_E2605_q_gap :
 (1/3000:ℝ) ≤ 1-geometricRatio := by
 let x:ℝ := 9*FearlessExplicit2605.C/10
 have hc := FearlessMomentGrid.scale_interval.1
 have hx : (1/2700:ℝ) ≤ x := by
   dsimp [x]
   norm_num at hc ⊢
   linarith
 have hxp : 0<x := lt_of_lt_of_le (by norm_num) hx
 have hden : 0<1+x := by linarith
 have hq : geometricRatio ≤ 1/(1+x) := by
   unfold geometricRatio
   change Real.exp (-x) ≤ 1/(1+x)
   rw [Real.exp_neg]
   rw [one_div]
   rw [inv_le_inv₀ (Real.exp_pos _) hden]
   simpa only [add_comm] using (Real.add_one_le_exp x)
 have hbound : 1/(1+x) ≤ 1 - (1/3000:ℝ) := by
   apply (div_le_iff₀ hden).mpr
   nlinarith [hx]
 linarith

private theorem actual_E2605_q_500001_bound:
 geometricRatio^(500001:ℕ) ≤ (3/8:ℝ)^191 := by
 have hC:=FearlessMomentGrid.scale_interval.1
 have hx191 : (191:ℝ) ≤ 9*FearlessExplicit2605.C/10 * (500001:ℝ) := by
   norm_num at hC ⊢
   linarith
 have hExp : Real.exp (-(9*FearlessExplicit2605.C/10 * (500001:ℝ))) ≤ Real.exp (-191) :=
   Real.exp_le_exp.mpr (by linarith)
 have hOld := FearlessTailNumeric.exp_neg_one_upper
 have hP := pow_le_pow_left₀ (Real.exp_pos _).le hOld 191
 rw [←Real.exp_nat_mul] at hP
 have hP' : Real.exp (-191) ≤ (3/8:ℝ)^191 := by
   simpa only [Nat.cast_ofNat,mul_neg_one] using hP
 calc
   geometricRatio^(500001:ℕ) = Real.exp (-(9*FearlessExplicit2605.C/10 * (500001:ℝ))) := by
      unfold geometricRatio
      rw [←Real.exp_nat_mul]
      congr 1
      ring
   _ ≤ Real.exp (-191) := hExp
   _ ≤ (3/8:ℝ)^191 := hP' 

/-- The TRUE complete E2605 H1 differs from the original first 500000
Hasse-Weil Fourier moment integrals by LESS THAN 10^-68, fully kernel
certified from the REAL C interval, the actual elliptic coefficient
bound and exact measure-theoretic infinite-tail majorization. -/
theorem true_E2605_H1_first_500000_certified_error_lt_1e68 :
  |FearlessExplicitClose.H 1 - certifiedPartialFirstMoment 500000| <
      (1/10^68:ℝ) := by
 let C:=FearlessExplicit2605.C
 let q:=geometricRatio
 have hC:0<C:=FearlessExplicit2605.Cpos
 have hC2 : (1/10000000:ℝ) ≤ C^2 := by
   have h:=actual_C_simpler_lower
   change (1/2500:ℝ)≤C at h
   nlinarith [sq_nonneg (C-1/2500)]
 have hqgap : (1/3000:ℝ)≤1-q := actual_E2605_q_gap
 have hden : (1/30000000000:ℝ) ≤ C^2*(1-q) := by
   calc
      (1/30000000000:ℝ) = (1/10000000:ℝ)*(1/3000:ℝ) := by norm_num
      _ ≤ C^2*(1-q) := mul_le_mul hC2 hqgap (by norm_num) (sq_nonneg _)
 have hdenpos:0<C^2*(1-q) := lt_of_lt_of_le (by norm_num) hden
 have hfac : 100/(C^2*(1-q)) ≤ (3000000000000:ℝ) := by
   apply (div_le_iff₀ hdenpos).mpr
   nlinarith [hden]
 have hpow := actual_E2605_q_500001_bound
 have hq0:0≤q:=geometricRatio_nonneg
 have hbound := true_E2605_first_moment_CERTIFIED_truncation 500000
 calc
    |FearlessExplicitClose.H 1 - certifiedPartialFirstMoment 500000| ≤
      100*q^(500001:ℕ)/(C^2*(1-q)) := hbound
    _ = (100/(C^2*(1-q)))*q^(500001:ℕ) := by ring
    _ ≤ (3000000000000:ℝ)*(3/8:ℝ)^191 :=
       mul_le_mul hfac hpow (pow_nonneg hq0 _) (by norm_num)
    _ < (1/10^68:ℝ) := by norm_num

#print axioms true_E2605_H1_first_500000_certified_error_lt_1e68
end ExactE2605H1Tail
