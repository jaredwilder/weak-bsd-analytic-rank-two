import ExactLinearRationalTransfer
import Mathlib
/-!
SHARPEST ACTUAL E80755 even-conductor central analytic tail:
if all even-index elliptic Fourier coefficients vanish, then for
an even K the infinite tail only has odd n; by global |a_n|≤2n,

  |tail| ≤ 2*q^(K+1)/(C*(1-q^2)).

Proof is entirely exact: true tsum even/odd decomposition,
nonnegativity, absolute convergence and closed geometric sum.
This removes almost 2x of kernel numerical work versus linear
coefficient tail without parity.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open Real

theorem exact_odd_linear_weighted_central_tail_bound
    (a:ℕ→ℝ) (hquad:∀ k, |a k|≤((k:ℝ)+1)^2)
    (hlinear:∀ k, |a k|≤2*((k+1:ℕ):ℝ))
    (hOddZero:∀ k, Odd k→a k=0)
    (q:ℝ) (hq0:0≤q) (hq1:q<1)
    (C:ℝ) (hC:0<C) (K:ℕ) (hK:Even K) :
  |∑' j:ℕ, a (j+K)*q^(j+K+1)/(C*((j+K+1:ℕ):ℝ))| ≤
     2*q^(K+1)/(C*(1-q^2)) := by
  let f:ℕ→ℝ := fun k => a k*q^(k+1)/(C*((k+1:ℕ):ℝ))
  let g:ℕ→ℝ := fun j => (2/C)*q^(2*j+K+1)
  have hs : Summable f := hseries_summable a hquad q hq0 hq1 C hC
  have hsumShift : Summable (fun j:ℕ => f (j+K)) :=
    (summable_nat_add_iff K).mpr hs
  have hsEven : Summable (fun j:ℕ => f (2*j+K)) := by
    have hinj : Function.Injective (fun j:ℕ => 2*j) := by
      intro i j h
      omega
    simpa only [Function.comp_apply] using hsumShift.comp_injective hinj
  have hodd (j:ℕ) : f (2*j+1+K)=0 := by
    have hpar : Odd (2*j+1+K) := by
      have hh : Odd (2*j+1) := by omega
      exact hh.add_even hK
    dsimp [f]
    rw [hOddZero _ hpar,zero_mul,zero_div]
  have hsOdd : Summable (fun j:ℕ => f (2*j+1+K)) := by
    simp only [hodd]
    exact summable_zero
  have htailEven : (∑'j:ℕ, f (j+K)) =
      (∑'j:ℕ,f (2*j+K)) := by
    have hsplit := tsum_even_add_odd hsEven hsOdd
    have h0 : (∑'j:ℕ,f (2*j+1+K))=0 := by
      simp only [hodd,tsum_zero]
    rw [h0,add_zero] at hsplit
    exact hsplit.symm
  have hq2 : q^2<1 := by nlinarith [sq_nonneg q]
  have hsgeom : Summable (fun j:ℕ => (q^2)^j) :=
    summable_geometric_of_lt_one (sq_nonneg q) hq2
  have hsg : Summable g := by
    have hh := hsgeom.mul_left ((2/C)*q^(K+1))
    apply hh.congr
    intro j
    dsimp [g]
    rw [show 2*j+K+1=K+1+2*j by omega,pow_add,pow_mul]
    ring
  have hfg (j:ℕ) : ‖f (2*j+K)‖ ≤ g j := by
    have hp : (0:ℝ)<((2*j+K+1:ℕ):ℝ) := by positivity
    have hb : |a (2*j+K)|/((2*j+K+1:ℕ):ℝ) ≤ 2 := by
      apply (div_le_iff₀ hp).mpr
      have hh := hlinear (2*j+K)
      nlinarith
    have hq : 0≤q^(2*j+K+1) := pow_nonneg hq0 _
    dsimp [f,g]
    rw [abs_div,abs_mul,abs_of_nonneg hq,
      abs_of_pos (mul_pos hC hp)]
    calc
      |a (2*j+K)| * q^(2*j+K+1)/(C*((2*j+K+1:ℕ):ℝ)) =
        (|a (2*j+K)|/((2*j+K+1:ℕ):ℝ))*(q^(2*j+K+1)/C) := by ring
      _ ≤ 2*(q^(2*j+K+1)/C) :=
        mul_le_mul_of_nonneg_right hb (div_nonneg hq hC.le)
      _ = 2/C*q^(2*j+K+1) := by ring
  have hsfx : Summable (fun j:ℕ => f (2*j+K)) :=
    hsg.of_norm_bounded hfg
  calc
   |∑' j:ℕ, a (j+K)*q^(j+K+1)/(C*((j+K+1:ℕ):ℝ))| =
      ‖∑'j:ℕ, f (j+K)‖ := by rfl
   _ = ‖∑'j:ℕ,f (2*j+K)‖ := by rw [htailEven]
   _ ≤ ∑'j:ℕ,‖f (2*j+K)‖ := norm_tsum_le_tsum_norm hsfx.norm
   _ ≤ ∑'j:ℕ,g j := hsfx.norm.tsum_le_tsum hfg hsg
   _ = 2*q^(K+1)/(C*(1-q^2)) := by
       change (∑'j:ℕ,(2/C)*q^(2*j+K+1)) = _
       have he (j:ℕ) : (2/C)*q^(2*j+K+1) =
           ((2/C)*q^(K+1))*(q^2)^j := by
          rw [show 2*j+K+1=K+1+2*j by omega,pow_add,pow_mul]
          ring
       simp_rw [he]
       rw [tsum_mul_left,tsum_geometric_of_lt_one (sq_nonneg q) hq2]
       have hcne : C≠0 := hC.ne'
       have hqne : 1-q^2≠0 := sub_ne_zero.mpr (ne_of_gt hq2)
       field_simp [hcne,hqne]

#print axioms exact_odd_linear_weighted_central_tail_bound
end GPT6Aux80755Pos
