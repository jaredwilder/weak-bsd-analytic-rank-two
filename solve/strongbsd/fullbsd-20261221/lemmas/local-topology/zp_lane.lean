import Mathlib

/-! zp_lane (obligation master 12-22): RS57b's two guarded topology goals, Q4a_Zp_open and Q4a_Zp_inducing,
fired alone on plain Mathlib d13f23b7. Each alternative of RS57b's `first | ...` gets its own example, so the log
names exactly which route closes the goal (an error in an example = that route fails). -/

open IsDedekindDomain

namespace ZpLane

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

/-- RS57b `?Q4a_Zp_open`, route 1. -/
example : IsOpen (Set.range (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))) := by
  convert Valued.isOpen_integer (v.adicCompletion ℚ) using 1
  exact Subtype.range_coe

/-- RS57b `?Q4a_Zp_open`, route 2. -/
example : IsOpen (Set.range (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))) := by
  convert Valued.isOpen_integer (v.adicCompletion ℚ) using 1
  ext x; simp

/-- RS57b `?Q4a_Zp_inducing`, route 1. -/
example : Topology.IsInducing (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) :=
  Topology.IsInducing.subtypeVal

/-- Backup for `?Q4a_Zp_open`: the range is the integer subring, which is open. -/
theorem zp_open : IsOpen (Set.range (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))) := by
  have h : Set.range (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) =
      ((v.adicCompletionIntegers ℚ : ValuationSubring (v.adicCompletion ℚ)) : Set (v.adicCompletion ℚ)) := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  rw [h]
  exact Valued.isOpen_integer (v.adicCompletion ℚ)

/-- Backup for `?Q4a_Zp_inducing`. -/
theorem zp_inducing : Topology.IsInducing (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) := by
  show Topology.IsInducing (Subtype.val : v.adicCompletionIntegers ℚ → v.adicCompletion ℚ)
  exact Topology.IsInducing.subtypeVal

end ZpLane

#print axioms ZpLane.zp_open
#print axioms ZpLane.zp_inducing
