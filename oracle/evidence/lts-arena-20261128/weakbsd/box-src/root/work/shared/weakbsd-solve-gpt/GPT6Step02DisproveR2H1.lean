import GPT6Step02R2H1Obstruction
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2
import Mathlib
/-!
EXACT DISPROOF OF FALSE INTERMEDIATE R2.H1.
The imported official reduction file was copied byte-for-byte; see SHA256.

This does NOT refute BSD. It refutes the particular stronger,
mathematically inconsistent pointwise Gamma-completion prerequisite.
-/

namespace GPT6Step02Disproof

theorem official_R2_H1_is_false :
    ¬ OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H1 := by
  intro h
  let E : WeierstrassCurve.Affine ℚ :=
    (WeierstrassCurve.ofJ (0 : ℚ)).toAffine
  haveI : E.IsElliptic := inferInstance
  obtain ⟨N, L, P, hN, hL, hP, hk, hSelf, hComp, hReal⟩ := h E
  exact GPT6Step02R2.no_pointwise_gamma_R2_anyE E N L P
    hL hP hk hSelf hComp

#print axioms official_R2_H1_is_false
end GPT6Step02Disproof
