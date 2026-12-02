import CMHornerData
import CoarseHorner_05
import CoarseWitness21
import RealNodePair_020
import RealNodePair_023
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 5, original node indices 167 and 189.
The rational bounds are exactly the input integers of CoarseHorner_05. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_05_real_exponential_brackets :
    ((98842555302078113512833001949679057:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 5) ∧
    ((98216277492425795368248885623793234:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (5+1)) := by
  constructor
  · have hIndex : idx 5=167 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 5)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_167).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (5+1)=189 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (5+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_189).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_05_real_exponential_brackets
end GPT6ShortGrid
