import FinitePolynomialListBridge
import Mathlib
/-!
PRODUCTION GENERIC sparse coefficient list algebra. An executable
array/list of ordered (exponent, signed coefficient) pairs induces
both signed sparse polynomial lists exactly. The purely mathematical
semantics are proved in Lean independent of all E2605 data.
-/
namespace GPT6CoeffTable
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def positivePairsOf (L : List (ℕ × ℤ)) : List (ℕ × ℕ) :=
  L.filterMap (fun p => if 0 < p.2 then some (p.1,p.2.toNat) else none)

def negativePairsOf (L : List (ℕ × ℤ)) : List (ℕ × ℕ) :=
  L.filterMap (fun p => if p.2 < 0 then some (p.1,(-p.2).toNat) else none)

/-- A raw indexed coefficient array converted to positive sparse terms
is equivalent to directly filtering the same positive coefficient data. -/
theorem positiveTermsOf_eq_positivePairsOf_map
    (g : ℕ → ℤ) (L : List ℕ) :
    positiveTermsOf g L =
      positivePairsOf (L.map (fun n => (n, g n))) := by
  unfold positiveTermsOf positivePairsOf
  rw [List.filterMap_map]
  rfl

/-- Same exact signed identity for negative coefficient magnitudes. -/
theorem negativeTermsOf_eq_negativePairsOf_map
    (g : ℕ → ℤ) (L : List ℕ) :
    negativeTermsOf g L =
      negativePairsOf (L.map (fun n => (n, g n))) := by
  unfold negativeTermsOf negativePairsOf
  rw [List.filterMap_map]
  rfl

/-- No information loss across concatenating independently checked
coefficient shards: signed filtering commutes with joining. -/
theorem positivePairs_append (L R : List (ℕ × ℤ)) :
    positivePairsOf (L ++ R) =
      positivePairsOf L ++ positivePairsOf R := by
  exact List.filterMap_append

theorem negativePairs_append (L R : List (ℕ × ℤ)) :
    negativePairsOf (L ++ R) =
      negativePairsOf L ++ negativePairsOf R := by
  exact List.filterMap_append

#print axioms positiveTermsOf_eq_positivePairsOf_map
#print axioms negativeTermsOf_eq_negativePairsOf_map
#print axioms positivePairs_append
end GPT6CoeffTable
