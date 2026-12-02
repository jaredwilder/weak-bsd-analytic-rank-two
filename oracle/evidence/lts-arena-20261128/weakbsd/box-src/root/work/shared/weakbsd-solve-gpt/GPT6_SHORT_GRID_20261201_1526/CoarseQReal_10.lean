import CMHornerData
import CoarseHorner_10
import CoarseWitness21
import RealNodePair_033
import RealNodePair_035
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 10, original node indices 264 and 281.
The rational bounds are exactly the input integers of CoarseHorner_10. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_10_real_exponential_brackets :
    ((92359909172210934016558664614152911:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 10) ∧
    ((89468169474381151412141425480640538:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (10+1)) := by
  constructor
  · have hIndex : idx 10=264 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 10)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_264).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (10+1)=281 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (10+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_281).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_10_real_exponential_brackets
end GPT6ShortGrid
