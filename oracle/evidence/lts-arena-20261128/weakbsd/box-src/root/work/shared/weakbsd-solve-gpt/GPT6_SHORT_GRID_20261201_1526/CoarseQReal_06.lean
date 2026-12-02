import CMHornerData
import CoarseHorner_06
import CoarseWitness21
import RealNodePair_023
import RealNodePair_026
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 6, original node indices 189 and 209.
The rational bounds are exactly the input integers of CoarseHorner_06. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_06_real_exponential_brackets :
    ((98216277907013037615846055109609457:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 6) ∧
    ((97361004815951008633786651294688737:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (6+1)) := by
  constructor
  · have hIndex : idx 6=189 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 6)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_189).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (6+1)=209 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (6+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_209).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_06_real_exponential_brackets
end GPT6ShortGrid
