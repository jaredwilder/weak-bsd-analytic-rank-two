import CMHornerData
import CoarseHorner_13
import CoarseWitness21
import RealNodePair_039
import RealNodePair_042
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 13, original node indices 317 and 337.
The rational bounds are exactly the input integers of CoarseHorner_13. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_13_real_exponential_brackets :
    ((79691006773721428800691644694603092:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 13) ∧
    ((71367320563122233783814488099421063:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (13+1)) := by
  constructor
  · have hIndex : idx 13=317 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 13)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_317).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (13+1)=337 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (13+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_337).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_13_real_exponential_brackets
end GPT6ShortGrid
