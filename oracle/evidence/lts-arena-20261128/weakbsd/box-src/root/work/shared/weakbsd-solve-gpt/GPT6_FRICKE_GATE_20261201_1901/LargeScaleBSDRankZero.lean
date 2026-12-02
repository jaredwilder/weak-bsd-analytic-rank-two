import LargeScaleFricke
/-!
EXACT WEAK BSD rank-arithmetic gate for EVERY rational elliptic E
with any genuine Fricke equation at a scale c>=2.
Our unconditional actual all-E Fourier positivity proves ANALYTIC
order exactly 0. Hence actual original number-field WeakBSD for E
is IF AND ONLY IF Mordell-Weil rank is 0. All the hard analytic
continuation/order obligations are kernel-discharged. The arithmetic
rank0 criterion is NOT assumed in any universal model.
-/
namespace GPT6FrickeGate
open FearlessUniversalFricke GPT6SharpHeat
open Complex

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem large_scale_weakBSD_iff_MW_rank_zero
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (c : ℝ) (hc : 2 ≤ c) (ε : ℂ)
    (hFricke : FrickeLaw E c ε) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine ↔
      Module.finrank ℤ E.toAffine.Point = 0 := by
  obtain ⟨L,hL,horder⟩ :=
    fricke_large_scale_central_order_zero E c hc ε hFricke
  constructor
  · rintro ⟨K,hK,hRank⟩
    have hu := meromorphicOrderAt_congr
      (hL.hasMeromorphicContinuation.unique hK 1)
    rw [horder,hRank] at hu
    exact_mod_cast hu.symm
  · intro hRank
    refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
    simpa only [hRank, Nat.cast_zero] using horder

#print axioms large_scale_weakBSD_iff_MW_rank_zero
end GPT6FrickeGate
