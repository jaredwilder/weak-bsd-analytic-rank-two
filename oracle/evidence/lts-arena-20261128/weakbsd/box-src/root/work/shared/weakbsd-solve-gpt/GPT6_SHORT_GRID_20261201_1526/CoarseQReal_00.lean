import CMHornerData
import CoarseHorner_00
import CoarseWitness21
import RealNodePair_000
import RealNodePair_006
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 0, original node indices 0 and 52.
The rational bounds are exactly the input integers of CoarseHorner_00. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_00_real_exponential_brackets :
    ((99957371058716215658864876725519763:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 0) ∧
    ((99880670748856874521497234295391326:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (0+1)) := by
  constructor
  · have hIndex : idx 0=0 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 0)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_000).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (0+1)=52 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (0+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_052).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_00_real_exponential_brackets
end GPT6ShortGrid
