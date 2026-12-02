import GaussTwistInfinite
import Mathlib
namespace GPT6HardGZK
private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 521) := ⟨by norm_num⟩
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

theorem chi5six : (quadraticChar (ZMod 5)) (6:ZMod 5) = (1:ℤ) := by
  have he : (6:ZMod 5)=(1:ZMod 5) := by decide
  rw [he]
  exact MulChar.map_one _

theorem chi521six : (quadraticChar (ZMod 521)) (6:ZMod 521) = (-1:ℤ) := by
  have hnonzero : (6:ZMod 521) ≠ 0 := by decide
  rw [quadraticChar_eq_pow_of_char_ne_two (by rw [ringChar.eq (ZMod 521) 521]; norm_num) hnonzero]
  have he : (6:ZMod 521)^(Fintype.card (ZMod 521)/2) ≠ 1 := by decide +kernel
  rw [ZMod.card] at he
  simpa only [ZMod.card, Nat.reduceDiv, he, if_false]

theorem chi5_522 : (quadraticChar (ZMod 5)) (522:ZMod 5) = (-1:ℤ) := by
  have hnonzero : (522:ZMod 5) ≠ 0 := by decide
  rw [quadraticChar_eq_pow_of_char_ne_two (by rw [ringChar.eq (ZMod 5) 5]; norm_num) hnonzero]
  have he : (522:ZMod 5)^(Fintype.card (ZMod 5)/2) ≠ 1 := by decide +kernel
  rw [ZMod.card] at he
  simpa only [ZMod.card, Nat.reduceDiv, he, if_false]

theorem chi521_522 : (quadraticChar (ZMod 521)) (522:ZMod 521) = (1:ℤ) := by
  have he : (522:ZMod 521)=(1:ZMod 521) := by decide
  rw [he]
  exact MulChar.map_one _

#print axioms chi5six
#print axioms chi521six
#print axioms chi5_522
#print axioms chi521_522
end GPT6HardGZK
