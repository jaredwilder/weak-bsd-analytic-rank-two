import CMHornerData
import CoarseHorner_04
import CoarseWitness21
import RealNodePair_018
import RealNodePair_020
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 4, original node indices 144 and 167.
The rational bounds are exactly the input integers of CoarseHorner_04. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_04_real_exponential_brackets :
    ((99264437308266178990596418435982376:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 4) ∧
    ((98842555032196903895992220890824817:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (4+1)) := by
  constructor
  · have hIndex : idx 4=144 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 4)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_144).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (4+1)=167 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (4+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_167).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_04_real_exponential_brackets
end GPT6ShortGrid
