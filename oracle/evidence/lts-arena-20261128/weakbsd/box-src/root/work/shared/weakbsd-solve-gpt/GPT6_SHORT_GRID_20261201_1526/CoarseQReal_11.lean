import CMHornerData
import CoarseHorner_11
import CoarseWitness21
import RealNodePair_035
import RealNodePair_037
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 11, original node indices 281 and 299.
The rational bounds are exactly the input integers of CoarseHorner_11. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_11_real_exponential_brackets :
    ((89468171809542117550496239308927868:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 11) ∧
    ((85304273844392202196800398319009186:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (11+1)) := by
  constructor
  · have hIndex : idx 11=281 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 11)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_281).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (11+1)=299 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (11+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_299).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_11_real_exponential_brackets
end GPT6ShortGrid
