import LogSharpCertificate
import FearlessGridWitness
import Mathlib
/-!
Collaboration follow-on: link sharp 1/49 dyadic rational-log bounds
to the ACTUAL log^3 weights used in the 617-panel rank-three integral
witness. The required per-node polynomial inequalities are explicit
inputs; this file does not pretend to have checked 618 node receipts.
-/
namespace GPT6WitnessBridge
open GPT6Strike Real Finset

noncomputable def lowerLog (t : ℝ) (k : ℕ) : ℝ :=
  (k:ℝ)*logPoly24 (logZ 2) +
      logPoly24 (logZ (t/(2:ℝ)^k))

noncomputable def upperLog (t : ℝ) (k : ℕ) : ℝ :=
  (k:ℝ)*(logPoly24 (logZ 2)+logError24Sharp 2) +
      logPoly24 (logZ (t/(2:ℝ)^k)) +
          logError24Sharp (t/(2:ℝ)^k)

/-- The exact cubic logarithm certificate:
  any two finite RATIONAL comparisons, after checking the dyadic range,
  yield a true real-cubic-log bracket at that fixed node. -/
theorem log_cube_of_finite_rational_receipt
    (t : ℝ) (k : ℕ) (lo hi : ℝ)
    (htLo : (2:ℝ)^k ≤ t)
    (htHi : t ≤ 2*(2:ℝ)^k)
    (hlo : lo ≤ (lowerLog t k)^3)
    (hhi : (upperLog t k)^3 ≤ hi) :
    lo ≤ (Real.log t)^3 ∧ (Real.log t)^3 ≤ hi := by
  obtain ⟨hl,hu⟩ :=
    GPT6Strike.log_dyadic_24term_interval_sharp t k htLo htHi
  change lowerLog t k ≤ Real.log t at hl
  change Real.log t ≤ upperLog t k at hu
  have htpos : 0 < t := by
    have := pow_pos (by norm_num : (0:ℝ)<2) k
    linarith
  have ht : 1 ≤ t := by
    have h1 : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    linarith
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have hUpper0 : 0 ≤ upperLog t k := hlog0.trans hu
  have hLower0 : 0 ≤ lowerLog t k := by
    unfold lowerLog
    have hratio : 1 ≤ t/(2:ℝ)^k := by
      apply (le_div_iff₀ (pow_pos (by norm_num) _)).mpr
      simpa using htLo
    have h2 : (2:ℝ)^k ≤ t := htLo
    have hZ2 := GPT6Strike.logZ_bounds 2 (by norm_num) (le_refl 2)
    have hZT := GPT6Strike.logZ_bounds (t/(2:ℝ)^k)
        hratio (by
          apply (div_le_iff₀ (pow_pos (by norm_num) _)).mpr
          simpa using htHi)
    have hPoly (z:ℝ) (hz:0≤z) : 0≤logPoly24 z := by
      unfold logPoly24
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro i hi
      exact div_nonneg (pow_nonneg hz _) (by positivity)
    exact add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (hPoly _ hZ2.1))
      (hPoly _ hZT.1)
  have hcubelo : (lowerLog t k)^3 ≤ (Real.log t)^3 :=
    pow_le_pow_left₀ hLower0 hl _
  have hcubehi : (Real.log t)^3 ≤ (upperLog t k)^3 :=
    pow_le_pow_left₀ hlog0 hu _
  exact ⟨hlo.trans hcubelo, hcubehi.trans hhi⟩

/-- Fixed-point specialization matching the exact integer records in
FearlessGridWitness (S=10^35). No postulated result about exp/log. -/
theorem log_cube_scaled_witness_node
    (node : ℤ) (k : ℕ) (l u : ℤ)
    (hNode : (2:ℝ)^k ≤ (node:ℝ)/(FearlessGridWitness.S:ℝ))
    (hNodeUpper : (node:ℝ)/(FearlessGridWitness.S:ℝ) ≤ 2*(2:ℝ)^k)
    (hl : (l:ℝ)/(FearlessGridWitness.S:ℝ) ≤
          (lowerLog ((node:ℝ)/(FearlessGridWitness.S:ℝ)) k)^3)
    (hu : (upperLog ((node:ℝ)/(FearlessGridWitness.S:ℝ)) k)^3 ≤
          (u:ℝ)/(FearlessGridWitness.S:ℝ)) :
    (l:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log ((node:ℝ)/(FearlessGridWitness.S:ℝ)))^3 ∧
    (Real.log ((node:ℝ)/(FearlessGridWitness.S:ℝ)))^3 ≤
        (u:ℝ)/(FearlessGridWitness.S:ℝ) := by
  exact log_cube_of_finite_rational_receipt _ k _ _ hNode hNodeUpper hl hu

#print axioms log_cube_of_finite_rational_receipt
#print axioms log_cube_scaled_witness_node
end GPT6WitnessBridge
