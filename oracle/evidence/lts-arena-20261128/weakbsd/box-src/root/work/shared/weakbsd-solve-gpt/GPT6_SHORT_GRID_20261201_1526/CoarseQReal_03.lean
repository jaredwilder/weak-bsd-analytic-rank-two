import CMHornerData
import CoarseHorner_03
import CoarseWitness21
import RealNodePair_014
import RealNodePair_018
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 3, original node indices 118 and 144.
The rational bounds are exactly the input integers of CoarseHorner_03. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_03_real_exponential_brackets :
    ((99559790168963374325891065892693716:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 3) ∧
    ((99264437136388920294054016774865478:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (3+1)) := by
  constructor
  · have hIndex : idx 3=118 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 3)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_118).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (3+1)=144 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (3+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_144).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_03_real_exponential_brackets
end GPT6ShortGrid
