import Mathlib

/-- Shot 3 (4) core: in GL2(F2) every element of order 3 has det(1 - s) = 1, so a Frobenius
in that class gives #E(F_l) = det(1 - Frob) odd. Checked over all 16 matrices. -/
theorem order3_det_one_sub (s : Matrix (Fin 2) (Fin 2) (ZMod 2)) (h3 : s ^ 3 = 1) (h1 : s ≠ 1) :
    (1 - s).det = 1 := by
  revert h3 h1
  revert s
  decide

/-- the same with det(1 - s) unfolded to the trace form 1 - tr s + det s. -/
theorem order3_trace_form (s : Matrix (Fin 2) (Fin 2) (ZMod 2)) (h3 : s * s * s = 1) (h1 : s ≠ 1) :
    1 - s.trace + s.det = 1 := by
  revert h3 h1
  revert s
  decide

#print axioms order3_det_one_sub
#print axioms order3_trace_form
