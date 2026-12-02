import CMHornerData
import CoarseHorner_18
import CoarseWitness21
import RealNodePair_051
import RealNodePair_053
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 18, original node indices 411 and 426.
The rational bounds are exactly the input integers of CoarseHorner_18. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_18_real_exponential_brackets :
    ((23214659883393477628769840037569650:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 18) ∧
    ((14008750303560857245824882483148221:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (18+1)) := by
  constructor
  · have hIndex : idx 18=411 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 18)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_411).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (18+1)=426 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (18+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_426).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_18_real_exponential_brackets
end GPT6ShortGrid
