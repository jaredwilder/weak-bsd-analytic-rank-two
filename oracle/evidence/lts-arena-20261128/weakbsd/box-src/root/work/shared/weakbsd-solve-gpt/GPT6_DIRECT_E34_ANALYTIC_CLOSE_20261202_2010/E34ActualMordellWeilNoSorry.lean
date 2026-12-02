import E34TrueHeightDescentInput
import Mathlib.RingTheory.Finiteness.Defs
/-! DIRECT BSD RANK: genuine Mordell-Weil finite generation for E34,
from actual 2-descent + native elliptic Northcott + uniform parallelogram.
No imported Mordell-Weil axiom, sorry, or finite-generation premise. -/
namespace R2D
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_E34_group_finitely_generated : AddGroup.FG E34.Point := by
  haveI : Finite (E34.Point ⧸ (zsmulAddGroupHom (α:=E34.Point) 2).range) :=
    actual_2quotient_finite
  have hq : (nsmulAddMonoidHom (α:=E34.Point) 2).range =
       (zsmulAddGroupHom (α:=E34.Point) 2).range := by
    ext P
    simp only [AddMonoidHom.mem_range]
    rfl
  have hfin : (nsmulAddMonoidHom (α:=E34.Point) 2).range.FiniteIndex := by
    rw [hq]
    exact (AddSubgroup.finiteIndex_iff_finite_quotient).mpr inferInstance
  obtain ⟨C,hC⟩ := e34_height_parallelogram_true
  exact @AddCommGroup.fg_of_descent' E34.Point _
    hE34 C hfin e34_height_nonneg_true hC e34_Northcott_true

#print axioms actual_E34_group_finitely_generated
end
end R2D

namespace E34DirectAnalytic
/-- Actual unconditional Mordell-Weil finite generation for the original
E34 group, NO `EllipticCurveRank.mordell_weil` `sorryAx`. -/
theorem actual_E34_MordellWeil_finite_no_axiom : Module.Finite ℤ R2.E.Point := by
  change Module.Finite ℤ R2D.E34.Point
  exact Module.Finite.iff_addGroup_fg.mpr R2D.actual_E34_group_finitely_generated

#print axioms actual_E34_MordellWeil_finite_no_axiom
end E34DirectAnalytic
