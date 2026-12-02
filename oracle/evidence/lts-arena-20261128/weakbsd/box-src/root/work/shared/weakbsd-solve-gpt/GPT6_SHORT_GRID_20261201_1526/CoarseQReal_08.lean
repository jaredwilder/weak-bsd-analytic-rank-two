import CMHornerData
import CoarseHorner_08
import CoarseWitness21
import RealNodePair_028
import RealNodePair_030
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 8, original node indices 228 and 246.
The rational bounds are exactly the input integers of CoarseHorner_08. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_08_real_exponential_brackets :
    ((96178768343111429277794433186590575:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 8) ∧
    ((94587324521808643039692080038479752:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (8+1)) := by
  constructor
  · have hIndex : idx 8=228 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 8)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_228).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (8+1)=246 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (8+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_246).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_08_real_exponential_brackets
end GPT6ShortGrid
