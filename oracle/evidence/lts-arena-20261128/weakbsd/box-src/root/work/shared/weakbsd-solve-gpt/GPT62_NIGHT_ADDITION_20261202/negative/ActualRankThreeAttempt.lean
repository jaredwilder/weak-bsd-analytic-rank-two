import CrossPrimePointTrace
/-! Unconditional rank-three attempt: no new assumptions. Expected to reject
unless the actual analytic-to-Euler-system/local-data implication is proved. -/
namespace GPT62NightAttempt
open CrossCloseE2605 CrossCloseKummerFp CrossCloseElliptic CrossCloseDescent
open GPT62Night
noncomputable section
local instance (priority := 2000) : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
local instance : DecidableEq K := Classical.decEq _
local instance : IsGalois ℚ K := IsAlgClosure.isGalois _ _
theorem actual_rank_three_unconditional :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  apply actual_descent_at_two (ZMod 2) Unit
  intro hNonzero
  aesop
#print axioms actual_rank_three_unconditional
end
end GPT62NightAttempt
