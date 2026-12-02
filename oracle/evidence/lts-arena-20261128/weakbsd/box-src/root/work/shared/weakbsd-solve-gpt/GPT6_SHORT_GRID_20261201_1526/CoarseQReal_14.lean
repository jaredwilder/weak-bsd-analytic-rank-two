import CMHornerData
import CoarseHorner_14
import CoarseWitness21
import RealNodePair_042
import RealNodePair_044
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 14, original node indices 337 and 357.
The rational bounds are exactly the input integers of CoarseHorner_14. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_14_real_exponential_brackets :
    ((71367326209335690151768076877968497:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 14) ∧
    ((60577005727294384970217204781314870:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (14+1)) := by
  constructor
  · have hIndex : idx 14=337 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 14)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_337).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (14+1)=357 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (14+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_357).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_14_real_exponential_brackets
end GPT6ShortGrid
