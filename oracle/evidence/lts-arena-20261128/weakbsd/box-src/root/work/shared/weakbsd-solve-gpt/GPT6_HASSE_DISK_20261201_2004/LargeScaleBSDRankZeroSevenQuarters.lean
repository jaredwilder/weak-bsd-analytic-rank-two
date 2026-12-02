import FrickeScaleSevenQuarters
/-!
EXACT WEAK BSD rank-zero subclass at NEW all-curve scale c>=7/4,
sharper than previous peer c>=2. Under a genuine self-dual Fricke
identity at that scale, the arithmetic WeakBSD assertion is EQUIVALENT
to MW rank=0, as actual Hasse-Weil analytic continuation and order0
are discharged kernel-clean. Fricke existence is a hypothesis; this
is NOT unconditional full BSD or a proof of rank0 for every curve.
-/
namespace GPT6HasseDisk
open FearlessUniversalFricke Complex
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem weakBSD_at_fricke_scale_seven_quarters_iff_rank_zero
    (E:WeierstrassCurve ℚ) [E.IsElliptic]
    (c:ℝ) (hc:(7/4:ℝ)≤c) (ε:ℂ)
    (hFricke:FrickeLaw E c ε) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine ↔
      Module.finrank ℤ E.toAffine.Point=0 := by
  obtain ⟨L,hL,horder⟩ :=
    fricke_scale_seven_quarters_central_order_zero E c hc ε hFricke
  constructor
  · rintro ⟨K,hK,hRank⟩
    have hu := meromorphicOrderAt_congr
      (hL.hasMeromorphicContinuation.unique hK 1)
    rw [horder,hRank] at hu
    exact_mod_cast hu.symm
  · intro hRank
    refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
    simpa only [hRank,Nat.cast_zero] using horder

#print axioms weakBSD_at_fricke_scale_seven_quarters_iff_rank_zero
end GPT6HasseDisk
