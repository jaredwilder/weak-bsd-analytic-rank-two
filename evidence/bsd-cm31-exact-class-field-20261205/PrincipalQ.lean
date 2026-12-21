import IntegralCM
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
/-! Genuine q-series of the principal discriminant -31 lattice. -/
namespace BSDClass
open Complex PeriodPair EisensteinSeries ArithmeticFunction BSDCM
open scoped ArithmeticFunction
noncomputable section
set_option maxHeartbeats 8000000
def Z : UpperHalfPlane := ⟨t,t_pos⟩
def q : ℝ := Real.exp (-Real.pi*Real.sqrt 31)
theorem q_pos : 0<q := Real.exp_pos _
theorem q_small : q<1/10000000 := by
  have hs : (11/2:ℝ)<Real.sqrt 31 := by
    have h := Real.sq_sqrt (show (0:ℝ)≤31 by norm_num)
    nlinarith [Real.sqrt_nonneg 31]
  have hpi := Real.pi_gt_d2
  have h : (17:ℝ)<Real.pi*Real.sqrt 31 := by nlinarith [mul_pos (sub_pos.mpr hpi) (sub_pos.mpr hs)]
  have he : (27/10:ℝ)<Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h16 : (10000000:ℝ)<Real.exp 17 := by
    rw [show (17:ℝ) = ((17:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact lt_of_le_of_lt (by norm_num) (pow_lt_pow_left₀ he (by norm_num) (by decide))
  have h17 : (10000000:ℝ)<Real.exp (Real.pi*Real.sqrt 31) :=
    h16.trans (Real.exp_lt_exp.mpr h)
  unfold q
  rw [neg_mul,Real.exp_neg]
  exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by simpa using h17)
theorem q_eq : Complex.exp (2*(Real.pi:ℂ)*I*t)=-(q:ℂ) := by
  unfold t BSDReal.D q
  have h : 2*(Real.pi:ℂ)*I*((1+(Real.sqrt 31:ℂ)*I)/2) =
      (Real.pi:ℂ)*I+((-Real.pi*Real.sqrt 31:ℝ):ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [h,Complex.exp_add,Complex.exp_pi_mul_I,←Complex.ofReal_exp]
  ring
theorem G_eis (n:ℕ) : base.G n=∑' v:Fin 2→ℤ,eisSummand (n:ℤ) v Z := by
  unfold PeriodPair.G
  let e := (finTwoArrowEquiv ℤ).trans ((Equiv.prodComm ℤ ℤ).trans base.latticeEquivProd.symm.toEquiv)
  rw [←e.tsum_eq (fun l:base.lattice=>((l:ℂ)^n)⁻¹)]
  apply tsum_congr
  intro v
  change (((base.latticeEquivProd.symm (v 1,v 0):base.lattice):ℂ)^n)⁻¹=_
  rw [base.latticeEquiv_symm_apply]
  simp [base,Z,eisSummand,zpow_natCast] <;> ring
  -- coordinates can be swapped with a separate equivalence if needed
def S (k:ℕ) : ℝ := ∑' n:ℕ+, ((sigma k) n:ℝ)*(-q)^(n:ℕ)
theorem G_series (n:ℕ) (hn:3≤n) (he:Even n) :
    base.G n=2*riemannZeta n+2*((-2*(Real.pi:ℂ)*I)^n/(n-1).factorial)*(S (n-1):ℂ) := by
  rw [G_eis,tsum_eisSummand_eq_tsum_sigma_mul_cexp_pow hn he]
  change _ = _
  rw [show (Z:ℂ)=t from rfl,q_eq]
  congr 1
  unfold S
  rw [Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro n
  push_cast
  rfl
theorem zeta6 : riemannZeta 6=(Real.pi:ℂ)^6/945 := by
  have h:=riemannZeta_two_mul_nat (k:=3) (by decide)
  norm_num [show bernoulli 6=1/42 by decide +kernel] at h
  linear_combination h
#print axioms q_small
#print axioms q_eq
end
end BSDClass
