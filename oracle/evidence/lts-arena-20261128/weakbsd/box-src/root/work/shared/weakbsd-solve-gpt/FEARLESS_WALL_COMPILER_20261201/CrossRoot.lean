import FourRoutes
/-! Global bridge across reduction roots. No new rank assumption is silently discharged. -/
namespace FearlessWallRoutes
open FearlessUniversalCloseV3 FearlessUniversalFricke FearlessUniversalRankAttack
theorem finite_generation_R1 :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H1 := finite_generation
theorem finite_order_R3 (h : Fricke) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H1 := by
  intro E hE
  obtain ⟨c,ε,hc,he,hf⟩ := h E
  obtain ⟨L,r,hL,hr,_,_,_⟩ := fricke_finite_jets E c hc ε he hf
  exact ⟨L,r,hL.hasMeromorphicContinuation,hr⟩
theorem R3_from_fricke
    (h : Fricke)
    (h0 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H2)
    (h1 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H3)
    (h2 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H4) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD :=
  OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.main (finite_order_R3 h) h0 h1 h2
#print axioms finite_generation_R1
#print axioms finite_order_R3
#print axioms R3_from_fricke
end FearlessWallRoutes
