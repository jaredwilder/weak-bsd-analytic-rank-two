import CMHornerData
import CoarseHorner_15
import CoarseWitness21
import RealNodePair_044
import RealNodePair_047
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel 15, original node indices 357 and 377.
The rational bounds are exactly the input integers of CoarseHorner_15. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_15_real_exponential_brackets :
    ((60577012848756155237910277273387684:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node 15) ∧
    ((47481108150406943686307729371379368:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node (15+1)) := by
  constructor
  · have hIndex : idx 15=357 := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 15)) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_357).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx (15+1)=377 := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx (15+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_377).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_15_real_exponential_brackets
end GPT6ShortGrid
