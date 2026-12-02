import Mathlib
private theorem scale3 (s d delta m w : ℝ) (hs : 0 < s)
    (h : d*s^2 ≤ delta*(m-s/10000)*w) :
    d/s ≤ (delta/s)*(m/s -1/10000)*(w/s) := by
  have hs3 : 0 < s^3 := pow_pos hs _
  have hi : d*s^2/s^3 ≤ (delta*(m-s/10000)*w)/s^3 :=
    (div_le_div_iff_of_pos_right hs3).mpr h
  calc
    d/s = d*s^2/s^3 := by field_simp <;> ring
    _ ≤ _ := hi
    _ = (delta/s)*(m/s -1/10000)*(w/s) := by field_simp <;> ring
#print axioms scale3
