import E34ActualMordellWeilNoSorry
/-! FULL native E34 algebraic rank == 2, this time UNCONDITIONAL,
actual Mordell-Weil finite generation kernel-proved from 2-descent +
genuine Northcott height, not imported sorry-backed MW declaration. -/
namespace E34DirectAnalytic
open WeierstrassCurve

/-- Genuine original E34 rank2 with NO hypotheses or custom axioms. -/
theorem actual_E34_algebraic_rank_two_no_axiom :
  Module.finrank ℤ R2.E.Point = 2 := by
  letI : Module.Finite ℤ R2.E.Point := actual_E34_MordellWeil_finite_no_axiom
  exact E34_rank_eq_two

#print axioms actual_E34_algebraic_rank_two_no_axiom
end E34DirectAnalytic
