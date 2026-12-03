import RouteJoin

namespace BSDRoute

def Indep (E : WeierstrassCurve.Affine ℚ) (n : ℕ) : Prop :=
  ∃ v : Fin n → E.Point, LinearIndependent ℤ v

theorem indep_iff_rank (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ) :
    Indep E n ↔ n ≤ Module.finrank ℤ E.Point := by
  haveI : Module.Finite ℤ E.Point := mordell_weil_Q E
  constructor
  · rintro ⟨v,hv⟩
    simpa using hv.fintype_card_le_finrank
  · intro hn
    exact exists_linearIndependent_of_le_finrank hn

-- On a genuine analytic order m the two obligations become threshold implications.
theorem lower_threshold (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (m : ℕ) :
    (Module.finrank ℤ E.Point ≤ m) ↔ (∀ n, Indep E n → n ≤ m) := by
  constructor
  · intro h n hn
    exact ((indep_iff_rank E n).mp hn).trans h
  · intro h
    exact h _ ((indep_iff_rank E _).mpr le_rfl)

theorem upper_threshold (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (m : ℕ) :
    (m ≤ Module.finrank ℤ E.Point) ↔ (∀ n, n ≤ m → Indep E n) := by
  constructor
  · intro h n hn
    exact (indep_iff_rank E n).mpr (hn.trans h)
  · intro h
    exact (indep_iff_rank E m).mp (h m le_rfl)

theorem rank_threshold_iff (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (m : ℕ) :
    (m = Module.finrank ℤ E.Point) ↔ (∀ n, Indep E n ↔ n ≤ m) := by
  constructor
  · intro h n
    rw [indep_iff_rank, h]
  · intro h
    exact le_antisymm ((upper_threshold E m).mpr (fun n hn => (h n).mpr hn))
      ((lower_threshold E m).mpr (fun n hn => (h n).mp hn))

theorem close_threshold (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hc : HasseWeil.HasMeromorphicContinuation E L)
    (m : ℕ) (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ))
    (h : ∀ n, Indep E n ↔ n ≤ m) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨L,hc,?_⟩
  rw [hm, (rank_threshold_iff E m).mpr h]

end BSDRoute

#print axioms BSDRoute.indep_iff_rank
#print axioms BSDRoute.lower_threshold
#print axioms BSDRoute.upper_threshold
#print axioms BSDRoute.rank_threshold_iff
#print axioms BSDRoute.close_threshold
#route_index BSDRoute.indep_iff_rank BSDRoute.lower_threshold BSDRoute.upper_threshold BSDRoute.rank_threshold_iff BSDRoute.close_threshold
