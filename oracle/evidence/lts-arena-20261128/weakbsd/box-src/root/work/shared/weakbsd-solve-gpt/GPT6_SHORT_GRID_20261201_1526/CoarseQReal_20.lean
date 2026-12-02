import CMHornerData
import CoarseHorner_20
import CoarseWitness21
import RealNodePair_055
import RealNodePair_057
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 20, original node indices 440 and 456.
The rational bounds are exactly the input integers of CoarseHorner_20. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_20_real_exponential_brackets :
    ((7476397659633226221340119400202765:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 20) ∧
    ((2843286707922621325608058142755493:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (20+1)) := by
  constructor
  · have hIndex : idx 20=440 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 20)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_440).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (20+1)=456 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (20+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_456).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_20_real_exponential_brackets
end GPT6ShortGrid
