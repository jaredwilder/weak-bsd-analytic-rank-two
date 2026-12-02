import EffectiveCanonicalHeight
/-! An actual numeric torsion threshold for the specific rank-three curve.
No GZK assumption in the height bound. The final height identity is
an explicitly separate hypothesis, not a proof of first moment zero. -/
namespace FearlessHeight
open FearlessSquarefreeAnalytic
set_option maxHeartbeats 10000000

theorem E2605_logK_le_69 : Real.log (K 2605)≤69 := by
  apply (Real.log_le_iff_le_exp (K_pos 2605 (by decide))).mpr
  have he : (27/10:ℝ)≤Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10) he 69
  rw [←Real.exp_nat_mul] at hp
  norm_num only [Nat.cast_ofNat,mul_one] at hp
  apply le_trans _ hp
  norm_num [K]

theorem E2605_comparison_23 (P:(W 2605).toAffine.Point) :
    |canonicalHeight (W 2605).toAffine P-P.mwHeight|≤23 := by
  apply (effective_canonical_comparison 2605 (by decide) P).trans
  linarith [E2605_logK_le_69]

theorem exp24_le_100b : Real.exp 24≤100000000000 := by
  have he : Real.exp 1≤(28/10:ℝ) := by linarith [Real.exp_one_lt_d9]
  have hp := pow_le_pow_left₀ (Real.exp_pos 1).le he 24
  rw [←Real.exp_nat_mul] at hp
  norm_num at hp ⊢
  linarith

theorem E2605_torsion_threshold :
    (1:ℝ)/10^46≤threshold 100000000000 := by norm_num [threshold,N]

theorem E2605_small_height_torsion (P:(W 2605).toAffine.Point)
    (h:canonicalHeight (W 2605).toAffine P≤(1:ℝ)/10^46) :
    IsOfFinAddOrder P := by
  apply explicit_torsion_gate (W 2605).toAffine 23 E2605_comparison_23 100000000000
    (by norm_num; exact exp24_le_100b) P
  exact h.trans E2605_torsion_threshold

theorem E2605_height_quantized (P:(W 2605).toAffine.Point) :
    canonicalHeight (W 2605).toAffine P=0 ∨
      (1:ℝ)/10^46<canonicalHeight (W 2605).toAffine P := by
  by_cases h:canonicalHeight (W 2605).toAffine P≤(1:ℝ)/10^46
  · exact Or.inl ((canonical_height_zero_iff _ P).mpr (E2605_small_height_torsion P h))
  · exact Or.inr (lt_of_not_ge h)

theorem E2605_first_moment_of_height_gap (P:(W 2605).toAffine.Point)
    (c:ℝ) (hc:0<c)
    (hGZ:FearlessExplicitClose.H 1=c*canonicalHeight (W 2605).toAffine P)
    (hsmall:FearlessExplicitClose.H 1≤c/10^46) :
    FearlessExplicitClose.H 1=0 := by
  have hh : canonicalHeight (W 2605).toAffine P≤1/10^46 := by
    by_contra hn
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hc
    rw [←hGZ] at hh
    linarith only [hh,hsmall,show c*(1/10^46:ℝ)=c/10^46 by ring]
  rw [hGZ,(canonical_height_zero_iff _ P).mpr (E2605_small_height_torsion P hh),mul_zero]

theorem E2605_BSD_of_height_gap (P:(W 2605).toAffine.Point)
    (c:ℝ) (hc:0<c)
    (hGZ:FearlessExplicitClose.H 1=c*canonicalHeight (W 2605).toAffine P)
    (hsmall:FearlessExplicitClose.H 1≤c/10^46) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine :=
  FearlessLocalFricke.E2605_peer_verified.mpr (E2605_first_moment_of_height_gap P c hc hGZ hsmall)

#print axioms E2605_logK_le_69
#print axioms E2605_comparison_23
#print axioms E2605_small_height_torsion
#print axioms E2605_height_quantized
#print axioms E2605_BSD_of_height_gap
end FearlessHeight
