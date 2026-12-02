import FormalConjectures.Millennium.BSD
import Mathlib
theorem GPT62Whole : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  change ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point
  apply_rules [Exists.intro, And.intro]
  all_goals exact?
#print axioms GPT62Whole
