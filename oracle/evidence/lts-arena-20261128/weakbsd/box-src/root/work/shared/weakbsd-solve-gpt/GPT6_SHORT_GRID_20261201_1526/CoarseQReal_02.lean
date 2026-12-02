import CMHornerData
import CoarseHorner_02
import CoarseWitness21
import RealNodePair_011
import RealNodePair_014
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 2, original node indices 88 and 118.
The rational bounds are exactly the input integers of CoarseHorner_02. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_02_real_exponential_brackets :
    ((99756732853042191865361547563358227:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 2) ∧
    ((99559790065947479260020634006497759:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (2+1)) := by
  constructor
  · have hIndex : idx 2=88 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 2)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_088).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (2+1)=118 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (2+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_118).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_02_real_exponential_brackets
end GPT6ShortGrid
