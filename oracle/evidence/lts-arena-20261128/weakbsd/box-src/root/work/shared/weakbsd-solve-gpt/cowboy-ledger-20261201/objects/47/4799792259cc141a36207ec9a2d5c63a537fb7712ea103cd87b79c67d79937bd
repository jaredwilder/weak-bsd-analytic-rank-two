import EllipticTenth
import EllipticLogDerivative
import GPTConsolidatedFinalCore
/-!
SOLVE campaign III — exact unweakened BSD whole theorem attack.
The universal right-half-plane log, disk and normalization are
present and verified; the final analytic-continuation and
central arithmetic rank-equality barriers are fired explicitly.
The file is EXPECTED TO FAIL; no admitted predecessor may be used.
-/
namespace GPT6Campaign3
set_option maxHeartbeats 30000

theorem full_target_via_right_log
    : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hRightLog := elliptic_logarithmic_derivative_right
    E (5 : ℂ) (by norm_num)
  have hDisk := elliptic_uniform_disk_tenth
    E (6 : ℂ) (by norm_num)
  have hModular : ∃ L : ℂ → ℂ,
      HasseWeil.HasAnalyticContinuation E L := by
    first | exact? | aesop
  obtain ⟨L,hL⟩ := hModular
  obtain ⟨r,hr⟩ :=
    GPT6WeakBSD.rat_finite_analytic_order_of_continuation E L hL
  have hCentralRank : r = Module.finrank ℤ E.Point := by
    first | exact? | aesop
  exact ⟨L,hL.hasMeromorphicContinuation, by rw [hr,hCentralRank]⟩

theorem full_target_via_two_inequalities
    : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hModular : ∃ L : ℂ → ℂ,
      HasseWeil.HasAnalyticContinuation E L := by
    first | exact? | aesop
  obtain ⟨L,hL⟩ := hModular
  have hLower : (Module.finrank ℤ E.Point : ℕ∞) ≤
      analyticOrderAt L 1 := by
    first | exact? | aesop
  have hUpper : analyticOrderAt L 1 ≤
      (Module.finrank ℤ E.Point : ℕ∞) := by
    first | exact? | aesop
  have hEq : analyticOrderAt L 1 = (Module.finrank ℤ E.Point : ℕ∞) :=
    le_antisymm hUpper hLower
  refine ⟨L,hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq,hEq]
  rfl

#print axioms full_target_via_right_log
#print axioms full_target_via_two_inequalities
end GPT6Campaign3
