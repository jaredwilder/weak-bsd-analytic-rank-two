import CMHornerData
import CoarseHorner_09
import CoarseWitness21
import RealNodePair_030
import RealNodePair_033
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 9, original node indices 246 and 264.
The rational bounds are exactly the input integers of CoarseHorner_09. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_09_real_exponential_brackets :
    ((94587325756263456760781100295592083:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 9) ∧
    ((92359907450624474372605706524539409:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (9+1)) := by
  constructor
  · have hIndex : idx 9=246 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 9)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_246).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (9+1)=264 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (9+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_264).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_09_real_exponential_brackets
end GPT6ShortGrid
