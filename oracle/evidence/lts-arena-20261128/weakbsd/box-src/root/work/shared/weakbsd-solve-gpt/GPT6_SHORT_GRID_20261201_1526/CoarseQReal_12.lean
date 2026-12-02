import CMHornerData
import CoarseHorner_12
import CoarseWitness21
import RealNodePair_037
import RealNodePair_039
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 12, original node indices 299 and 317.
The rational bounds are exactly the input integers of CoarseHorner_12. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_12_real_exponential_brackets :
    ((85304277024355849778641345157434471:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 12) ∧
    ((79691002530812104864828334711257180:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (12+1)) := by
  constructor
  · have hIndex : idx 12=299 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 12)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_299).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (12+1)=317 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (12+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_317).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_12_real_exponential_brackets
end GPT6ShortGrid
