import ActualSahDetection
import HeegnerCosetPair
import InfiniteTrueKolyvagin3
/-! An actual special-case closing attempt, with unconditional all-prime
division and genuine prime candidates. Rejection means missing arithmetic data. -/
namespace GPT62NullAttempt
open CrossCloseE2605 CrossCloseKummerFp CrossCloseElliptic CrossCloseDescent GPT62Null
noncomputable section
local instance (priority := 2000) : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
local instance : DecidableEq K := Classical.decEq _
local instance : IsGalois ℚ K := IsAlgClosure.isGalois _ _
theorem actual_rank_three_unconditional :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply actual_descent_all_primes 3 (H G Geo 3) {q:ℕ // GPT6OddPrimeDivision.isTrueKolyvagin3Candidate q}
  intro hNonzero
  aesop
#print axioms actual_rank_three_unconditional
end
end GPT62NullAttempt
