import CMHornerData
import CoarseHorner_07
import CoarseWitness21
import RealNodePair_026
import RealNodePair_028
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 7, original node indices 209 and 228.
The rational bounds are exactly the input integers of CoarseHorner_07. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_07_real_exponential_brackets :
    ((97361005426641203352778082814524454:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 7) ∧
    ((96178767464254116049842348863151011:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (7+1)) := by
  constructor
  · have hIndex : idx 7=209 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 7)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_209).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (7+1)=228 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (7+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_228).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_07_real_exponential_brackets
end GPT6ShortGrid
