import LogCubeReceipts
import Mathlib
/-!
Certificate compiler for 618 actual E2605 grid nodes:
a finite rational-only test, checked by Lean's kernel reduction,
is promoted to true upper/lower bounds of the analytic cubic logarithm.
This is the generic step from an external data generator to proof-carrying
integer witnesses; no unproved Real.log evaluation trusted.
-/
namespace GPT6WitnessBridge
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
open GPT6Strike Finset

def logZQ (t : ℚ) : ℚ := (t-1)/(t+1)
def logPoly24Q (z : ℚ) : ℚ :=
  2 * ∑ i ∈ Finset.range 24, z^(2*i+1)/(2*i+1)
def logError24SharpQ (t : ℚ) : ℚ :=
  2 * (logZQ t)^49/(49*(1-(logZQ t)^2))
def lowerLogQ (t : ℚ) (k : ℕ) : ℚ :=
  (k:ℚ)*logPoly24Q (logZQ 2) +
      logPoly24Q (logZQ (t/(2:ℚ)^k))
def upperLogQ (t : ℚ) (k : ℕ) : ℚ :=
  (k:ℚ)*(logPoly24Q (logZQ 2)+logError24SharpQ 2) +
      logPoly24Q (logZQ (t/(2:ℚ)^k)) +
          logError24SharpQ (t/(2:ℚ)^k)

theorem logZQ_cast (t : ℚ) :
    (logZQ t : ℝ) = GPT6Strike.logZ (t:ℝ) := by
  simp only [logZQ, GPT6Strike.logZ]
  push_cast
  rfl

theorem logPoly24Q_cast (z : ℚ) :
    (logPoly24Q z : ℝ) = GPT6Strike.logPoly24 (z:ℝ) := by
  simp only [logPoly24Q, GPT6Strike.logPoly24]
  push_cast
  rfl

theorem logError24SharpQ_cast (t : ℚ) :
    (logError24SharpQ t : ℝ) =
      GPT6Strike.logError24Sharp (t:ℝ) := by
  simp only [logError24SharpQ, GPT6Strike.logError24Sharp]
  push_cast
  rw [logZQ_cast]

theorem lowerLogQ_cast (t : ℚ) (k : ℕ) :
    (lowerLogQ t k : ℝ) = lowerLog (t:ℝ) k := by
  simp only [lowerLogQ, lowerLog]
  push_cast
  rw [logPoly24Q_cast, logPoly24Q_cast,
      logZQ_cast, logZQ_cast]
  congr 1 <;> push_cast <;> rfl

theorem upperLogQ_cast (t : ℚ) (k : ℕ) :
    (upperLogQ t k : ℝ) = upperLog (t:ℝ) k := by
  simp only [upperLogQ, upperLog]
  push_cast
  rw [logPoly24Q_cast, logPoly24Q_cast,
      logError24SharpQ_cast, logError24SharpQ_cast]
  rw [logZQ_cast, logZQ_cast]
  congr 1 <;> push_cast <;> rfl

/-- An arithmetic-only rational certificate for log-cube weights.
Every component is a decidable statement over rational numbers. -/
def ValidLogNode (t : ℚ) (k : ℕ) (l u : ℤ)
    (S : ℤ) : Prop :=
  (2:ℚ)^k ≤ t ∧ t ≤ 2*(2:ℚ)^k ∧
  (l:ℚ)/(S:ℚ) ≤ (lowerLogQ t k)^3 ∧
  (upperLogQ t k)^3 ≤ (u:ℚ)/(S:ℚ)

/-- Rational certificate implies real log^3 bounds, with integer
fixed-point endpoints exactly as in FearlessGridWitness.Cell. -/
theorem validLogNode_sound (t : ℚ) (k : ℕ)
    (l u S : ℤ) (h : ValidLogNode t k l u S) :
    (l:ℝ)/(S:ℝ) ≤ (Real.log (t:ℝ))^3 ∧
    (Real.log (t:ℝ))^3 ≤ (u:ℝ)/(S:ℝ) := by
  rcases h with ⟨hl,hu,hlow,hup⟩
  apply log_cube_of_finite_rational_receipt (t:ℝ) k
      ((l:ℝ)/(S:ℝ)) ((u:ℝ)/(S:ℝ))
  · exact_mod_cast hl
  · exact_mod_cast hu
  · rw [←lowerLogQ_cast]
    exact_mod_cast hlow
  · rw [←upperLogQ_cast]
    exact_mod_cast hup

#print axioms logZQ_cast
#print axioms logPoly24Q_cast
#print axioms logError24SharpQ_cast
#print axioms lowerLogQ_cast
#print axioms upperLogQ_cast
#print axioms validLogNode_sound
end GPT6WitnessBridge
