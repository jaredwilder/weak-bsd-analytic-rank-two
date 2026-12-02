import Mathlib
example : (letI : AddGroup ℤ := inferInstance; ∃x:ℤ, addOrderOf x=0) := by
  change ∃x:ℤ, addOrderOf x=0
  exact ⟨0,by simp⟩
example : (letI : AddGroup ℤ := inferInstance; ∃x:ℤ, 3 • x = 0) := by
  change ∃x:ℤ, 3 • x = 0
  exact ⟨0,by simp⟩
