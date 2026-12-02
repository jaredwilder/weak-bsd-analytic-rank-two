import Mathlib

/-! Weight agreement for the E41 close: Mathlib's quadratic character mod 41 equals the Farey file's
χ41 table (a ↦ 0 / 1 / −1 by a²⁰ mod 41), decided by the kernel over all of ZMod 41. -/

instance fact41 : Fact (Nat.Prime 41) := ⟨by norm_num⟩

theorem quadChar41_table : ∀ a : ZMod 41, (quadraticChar (ZMod 41) a : ℤ) =
    (if a.val % 41 = 0 then 0 else if a.val ^ 20 % 41 = 1 then 1 else -1) := by
  decide +kernel

#print axioms quadChar41_table
