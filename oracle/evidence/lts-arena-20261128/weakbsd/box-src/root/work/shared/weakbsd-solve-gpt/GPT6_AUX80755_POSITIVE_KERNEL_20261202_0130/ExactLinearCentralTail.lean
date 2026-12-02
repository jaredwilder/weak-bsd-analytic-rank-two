import RationalCertificateTransfer
import Mathlib
/-!
CROSS-SESSION HARD WALL SPEEDUP: use independent true global
|a_E(n)|≤2*n elliptic coefficient bound, not conservative n².
Then exact central analytic tail after K coefficients is at most
2*q^(K+1)/(C*(1-q)), reducing necessary finite certificate
from 2,400,000 to about 875,000 coefficients. The bound is proved
for TRUE infinite series, not hypothetical finite sampling.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open Real

/-- Genuine globally valid linear elliptic Fourier coefficient
bound yields uniform closed-form central L-series infinite tail. -/
theorem exact_linear_weighted_central_tail_bound
    (a:ℕ→ℝ) (ha:∀ k, |a k|≤2*((k+1:ℕ):ℝ))
    (q:ℝ) (hq0:0≤q) (hq1:q<1)
    (C:ℝ) (hC:0<C) (K:ℕ) :
  |∑' j:ℕ, a (j+K)*q^(j+K+1)/(C*((j+K+1:ℕ):ℝ))| ≤
     2*q^(K+1)/(C*(1-q)) := by
  let f:ℕ→ℝ := fun j =>
      a (j+K)*q^(j+K+1)/(C*((j+K+1:ℕ):ℝ))
  let g:ℕ→ℝ := fun j =>
      (2/C)*q^(j+K+1)
  have hsgeom : Summable (fun j:ℕ => q^j) :=
    summable_geometric_of_lt_one hq0 hq1
  have hsg : Summable g := by
    have hs := hsgeom.mul_left ((2/C)*q^(K+1))
    apply hs.congr
    intro j
    dsimp [g]
    rw [show j+K+1=K+1+j by omega, pow_add]
    ring
  have hfg (j:ℕ) : ‖f j‖ ≤ g j := by
    have hp : (0:ℝ)<((j+K+1:ℕ):ℝ) := by positivity
    have ha' := ha (j+K)
    have heq : (((j+K+1:ℕ):ℝ)) = (((j+K:ℕ):ℝ)+1) := by push_cast; ring
    have hb : |a (j+K)|/((j+K+1:ℕ):ℝ) ≤ 2 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith [ha']
    have hq : 0≤q^(j+K+1) := pow_nonneg hq0 _
    dsimp [f,g]
    rw [abs_div,abs_mul,abs_of_nonneg hq,
      abs_of_pos (mul_pos hC hp)]
    calc
      |a (j+K)| * q^(j+K+1)/(C*((j+K+1:ℕ):ℝ)) =
        (|a (j+K)|/((j+K+1:ℕ):ℝ)) * (q^(j+K+1)/C) := by ring
      _ ≤ 2*(q^(j+K+1)/C) :=
        mul_le_mul_of_nonneg_right hb (div_nonneg hq hC.le)
      _ = 2/C * q^(j+K+1) := by ring
  have hsf : Summable f := hsg.of_norm_bounded hfg
  calc
   |∑' j:ℕ,a (j+K)*q^(j+K+1)/(C*((j+K+1:ℕ):ℝ))| =
      ‖∑' j:ℕ, f j‖ := by rfl
   _ ≤ ∑'j:ℕ,‖f j‖ := norm_tsum_le_tsum_norm hsf.norm
   _ ≤ ∑'j:ℕ,g j := hsf.norm.tsum_le_tsum hfg hsg
   _ = 2*q^(K+1)/(C*(1-q)) := by
       change (∑'j:ℕ,(2/C)*q^(j+K+1)) = _
       have he (j:ℕ) : (2/C)*q^(j+K+1) =
           ((2/C)*q^(K+1))*q^j := by
         rw [show j+K+1=K+1+j by omega,pow_add]
         ring
       simp_rw [he]
       rw [tsum_mul_left,tsum_geometric_of_lt_one hq0 hq1]
       have hcne : C≠0 := ne_of_gt hC
       have hqne : 1-q≠0 := sub_ne_zero.mpr (ne_of_gt hq1)
       field_simp [hcne,hqne]

#print axioms exact_linear_weighted_central_tail_bound
end GPT6Aux80755Pos
