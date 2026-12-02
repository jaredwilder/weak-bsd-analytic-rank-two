#!/usr/bin/env python3
"""Aggregate 128 independently Lean-certified original true q K5000
tail inequalities into the exact 128 adaptive-variable-error proof
scaffold and a REAL uniform in-cell Fourier remainder theorem.
No numerical hypotheses, no postulated coefficient table.
"""
import json
from pathlib import Path
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_HARDCLOSE_20261201_1655')
c=json.loads((D/'K5000_BLOCK_OPTIMAL_128_CANDIDATE.json').read_text())
d=json.loads((D/'K5000_BLOCK_448_CANDIDATE.json').read_text())
indices=c['original_node_indices']
s='import K5000Grid128\nimport LinearTailMonotone\nimport ActualEulerTail\n'+''.join(f'import K5000TailNodes_{k:02d}\n' for k in range(16))
s+='''/-!
ACTUAL E2605 true heat Fourier tail with only K5000 terms. All
128 independently kernel-audited exact exponential block power
inequalities, original grid correspondence, and monotonicity of the
INFINITE linear-geometric tail together prove uniform error bounds
on all real t inside all 128 adaptive panels. No coefficient data
assumptions and no rank-one GZK premise in THIS module.
-/
namespace GPT6HardClose
open GPT6WitnessBridge GPT6CloseActualEuler GPT6CloseGrid
open GPT6FastHarness FearlessSeriesBracket MeasureTheory Set Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem k5_tail_radii_all_128 (i:ℕ) (hi:i<128) :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node i))
        5001 ≤ k5Epsilon i := by
  interval_cases i
'''
for j in range(128):
    idx=indices[j];E=d['eps_int'][idx]
    simpCmd = 'simpa [k5Node, k5Epsilon, hIdx, hError]' if E==1 else 'simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat]'
    s+=f'''  · have hIdx : k5Index {j} = {idx} := by decide
    have hError : k5ErrorInt {j} = {E} := by decide
    {simpCmd} using
      certified_tail_node_{idx:03d}
'''
s+='''
theorem true_actual_E2605_K5000_fourier_tail_all_128_panels
    (i:ℕ) (hi:i<128) (t:ℝ)
    (ht:t∈Ioc (k5Node i) (k5Node (i+1))) :
    |FearlessExplicit2605.F t -
      (∑ n ∈ GPT6CloseActualEuler.selected 5000,
        GPT6CloseGrid.approx GPT6CloseActualEuler.a
          FearlessExplicit2605.C t n)|
        ≤ k5Epsilon i := by
  have hOne : (1:ℝ) ≤ k5Node i := by
    rw [←k5Node_start]
    exact k5Node_monotone (Nat.zero_le i)
  have htpos : 0<t := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
      (hOne.trans ht.1.le)
  have h := true_E2605_linear_fourier_tail
       FearlessExplicit2605.C t
       FearlessExplicit2605.Cpos htpos 5000
  change
    |FearlessSeriesBracket.series GPT6CloseActualEuler.eCoeffs
         FearlessExplicit2605.C t -
      (∑ k ∈ Finset.range 5000,
        GPT6CloseActualEuler.eCoeffs k *
          (FearlessSeriesBracket.q FearlessExplicit2605.C t)^(k+1))|
    ≤ GPT6FastHarness.linearTail (FearlessSeriesBracket.q FearlessExplicit2605.C t) 5001 at h
  rw [←GPT6CloseActualEuler.F_eq_generic_series t,
      ←GPT6CloseActualEuler.finite_prefix_matches 5000 t] at h
  exact h.trans ((linearTail_antitone_time FearlessExplicit2605.C
       FearlessExplicit2605.Cpos 5001 (k5Node i) t ht.1.le
       (by linarith)).trans (k5_tail_radii_all_128 i hi))

#print axioms k5_tail_radii_all_128
#print axioms true_actual_E2605_K5000_fourier_tail_all_128_panels
end GPT6HardClose
'''
(D/'K5000TailAll128.lean').write_text(s)
print('OUTPUT',len(s),'bytes','branches',128)
