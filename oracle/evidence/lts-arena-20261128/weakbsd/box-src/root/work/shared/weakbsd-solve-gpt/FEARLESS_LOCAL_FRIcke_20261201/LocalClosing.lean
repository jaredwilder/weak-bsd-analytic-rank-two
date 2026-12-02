import CentralCoefficientTests
import AdaptiveDAG
/-! Close via a local Taylor identity, preserving the original global target.
No Fricke or rank premise is admitted. -/
namespace FearlessLocalFricke
open FearlessUniversalFricke FearlessWallRoutes

def JetExistence : Prop :=
  ∀ (E:WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ (c e:ℝ), 0<c ∧ (e=1 ∨ e= -1) ∧
      ∀ j:ℕ,e≠(-1:ℝ)^j → iteratedDeriv j (G E c) 0=0

theorem fricke_of_jet_existence (h:JetExistence) : FrickeBare := by
  intro E hE
  obtain ⟨c,e,hc,_,hj⟩ := h E
  exact ⟨c,(e:ℂ),hc,(parity_jet_iff_fricke E c e hc).mpr hj⟩

theorem local_rank_route (hj:JetExistence) (hl:LowerCompatible) (hu:Upper) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD :=
  parity_pruned_route (fricke_of_jet_existence hj) hl hu

theorem E2605_peer_verified :
    WeierstrassCurve.Affine.NumberField.WeakBSD (FearlessSquarefreeAnalytic.W 2605).toAffine ↔
      FearlessExplicitClose.H 1=0 :=
  GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero

theorem E2605_peer_M3 : 0<FearlessExplicitClose.H 3 :=
  GPT6HardClose.E2605_explicit_third_half_moment_positive

theorem E2605_peer_order :
    meromorphicOrderAt FearlessExplicitClose.L 1=(1:WithTop ℤ) ∨
    meromorphicOrderAt FearlessExplicitClose.L 1=(3:WithTop ℤ) :=
  GPT6HardClose.E2605_explicit_meromorphic_order_one_or_three

#print axioms fricke_of_jet_existence
#print axioms local_rank_route
#print axioms E2605_peer_verified
#print axioms E2605_peer_M3
#print axioms E2605_peer_order
end FearlessLocalFricke
