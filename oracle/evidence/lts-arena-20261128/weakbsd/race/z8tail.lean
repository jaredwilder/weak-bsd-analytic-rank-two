
/- /solve#3 step 9 (/jspace): kernel-decided control - hc(p) = p - #{(x,y) ∈ F_p² : y² = x³ - x}
   (= p + 1 - #Ẽ(F_p) with the point at infinity) at the split primes 5, 13, 17, 29, 37. -/
def affCount (p : ℕ) [NeZero p] : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card

set_option maxRecDepth 400000 in
theorem hc_eq_count_split :
    hc 5 = 5 - (affCount 5 : ℤ) ∧ hc 13 = 13 - (affCount 13 : ℤ) ∧ hc 17 = 17 - (affCount 17 : ℤ) ∧
    hc 29 = 29 - (affCount 29 : ℤ) ∧ hc 37 = 37 - (affCount 37 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms hc_eq_count_split
