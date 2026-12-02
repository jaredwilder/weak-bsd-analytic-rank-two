import CMHornerData
import CoarseHorner_16
import CoarseWitness21
import RealNodePair_047
import RealNodePair_049
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 16, original node indices 377 and 395.
The rational bounds are exactly the input integers of CoarseHorner_16. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_16_real_exponential_brackets :
    ((47481116444819605185810239149131892:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 16) ∧
    ((34513747106040192960895344150322809:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (16+1)) := by
  constructor
  · have hIndex : idx 16=377 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 16)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_377).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (16+1)=395 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (16+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_395).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_16_real_exponential_brackets
end GPT6ShortGrid
