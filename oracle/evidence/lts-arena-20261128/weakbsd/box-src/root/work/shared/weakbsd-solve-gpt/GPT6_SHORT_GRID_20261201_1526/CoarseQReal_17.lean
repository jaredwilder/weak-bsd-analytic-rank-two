import CMHornerData
import CoarseHorner_17
import CoarseWitness21
import RealNodePair_049
import RealNodePair_051
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 17, original node indices 395 and 411.
The rational bounds are exactly the input integers of CoarseHorner_17. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_17_real_exponential_brackets :
    ((34513755717167555434146515479724836:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 17) ∧
    ((23214651932190412706687245504534216:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (17+1)) := by
  constructor
  · have hIndex : idx 17=395 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 17)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_395).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (17+1)=411 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (17+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_411).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_17_real_exponential_brackets
end GPT6ShortGrid
