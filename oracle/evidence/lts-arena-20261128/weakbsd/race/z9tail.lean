
/- /solve#3 step 11 (/impossible): kernel control on the HARDEST wall - split recursion at p = 5
   (hc 25 = hc 5 * hc 5 - 5) and multiplicativity across split x inert (hc 45 = hc 9 * hc 5). -/
set_option maxRecDepth 1000000 in
theorem hc_split_control : hc 25 = hc 5 * hc 5 - 5 * hc 1 ∧ hc 45 = hc 9 * hc 5 := by
  refine ⟨?_, ?_⟩ <;> decide

#print axioms hc_split_control
