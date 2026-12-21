import KernelIndex
import ContinuationRoute

namespace BSDRoute
open Complex

-- Exact bridge from corrected modularity to the continuation obligation.
theorem cont_of_modularity (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hmod : modularity1 E) : Cont E := by
  obtain ⟨L,hL,_⟩ := BSDRoute_cont_of_modularity1 E hmod
  exact ⟨L,hL⟩

-- Kernel-check the composed route rather than trusting graph labels.
theorem assemble_modularity (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hmod : modularity1 E) (hl : Lower E) (hu : Upper E) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E :=
  assemble E (cont_of_modularity E hmod) hl hu

-- Under genuine corrected modularity the remaining debt is precisely the two inequalities.
theorem exact_rank_debt (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hmod : modularity1 E) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔ Lower E ∧ Upper E :=
  ⟨fun h => (decompose E h).2, fun h => assemble_modularity E hmod h.1 h.2⟩

-- A witness supplies both inequalities for all genuine continuations via uniqueness.
theorem all_orders_of_witness (E : WeierstrassCurve.Affine ℚ) (L : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L)
    (hl : (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1)
    (hu : meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.Point : WithTop ℤ)) :
    Lower E ∧ Upper E :=
  (decompose E (assemble_witness E L hc hl hu)).2

end BSDRoute

#print axioms BSDRoute.cont_of_modularity
#print axioms BSDRoute.assemble_modularity
#print axioms BSDRoute.exact_rank_debt
#print axioms BSDRoute.all_orders_of_witness
#route_index BSDRoute.cont_of_modularity BSDRoute.assemble_modularity BSDRoute.exact_rank_debt BSDRoute.all_orders_of_witness BSDRoute_cont_of_modularity1 fc_modularity_false fc_route_collapses
