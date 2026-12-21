import SolveReduce
import GapDConv1
import GapDLoc2

namespace BSDRoute
open Complex

-- The two inequalities are the exact debt, not a purported solution.
def Cont (E : WeierstrassCurve.Affine ℚ) : Prop :=
  ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

def Lower (E : WeierstrassCurve.Affine ℚ) : Prop :=
  ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
    (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

def Upper (E : WeierstrassCurve.Affine ℚ) : Prop :=
  ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.Point : WithTop ℤ)

theorem order_unique (E : WeierstrassCurve.Affine ℚ) (L L' : ℂ → ℂ)
    (h : HasseWeil.HasMeromorphicContinuation E L)
    (h' : HasseWeil.HasMeromorphicContinuation E L') :
    meromorphicOrderAt L 1 = meromorphicOrderAt L' 1 :=
  meromorphicOrderAt_congr (h.unique h' 1)

theorem assemble (E : WeierstrassCurve.Affine ℚ)
    (hc : Cont E) (hl : Lower E) (hu : Upper E) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  obtain ⟨L, hL⟩ := hc
  exact ⟨L, hL, le_antisymm (hu L hL) (hl L hL)⟩

theorem decompose (E : WeierstrassCurve.Affine ℚ)
    (h : WeierstrassCurve.Affine.NumberField.WeakBSD E) :
    Cont E ∧ Lower E ∧ Upper E := by
  obtain ⟨L, hL, heq⟩ := h
  refine ⟨⟨L, hL⟩, ?_, ?_⟩
  · intro M hM
    rw [order_unique E M L hM hL, heq]
  · intro M hM
    rw [order_unique E M L hM hL, heq]

theorem exact_debt (E : WeierstrassCurve.Affine ℚ) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔ Cont E ∧ Lower E ∧ Upper E :=
  ⟨decompose E, fun h => assemble E h.1 h.2.1 h.2.2⟩

theorem finite_order (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (h : HasseWeil.HasMeromorphicContinuation E L) :
    meromorphicOrderAt L 1 ≠ ⊤ :=
  GPT6WeakBSD.rat_meromorphic_continuation_finite_central_order E L h

-- A witness-specific route avoids demanding all continuations as hypotheses.
theorem assemble_witness (E : WeierstrassCurve.Affine ℚ) (L : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L)
    (hl : (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1)
    (hu : meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.Point : WithTop ℤ)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E :=
  ⟨L, hc, le_antisymm hu hl⟩

end BSDRoute

#print axioms BSDRoute.order_unique
#print axioms BSDRoute.assemble
#print axioms BSDRoute.decompose
#print axioms BSDRoute.exact_debt
#print axioms BSDRoute.finite_order
#print axioms BSDRoute.assemble_witness
#check Rat_weakBSD_of_inputs
#check Rat_continuation_of_inputs
#print axioms Rat_weakBSD_of_inputs
#print axioms Rat_continuation_of_inputs
#print axioms count_bridge_proved
#print axioms LFc_summable
#print axioms GapDLoc.euler_inv_mul_poly
