#!/usr/bin/env python3
"""Generate 128 independent REAL E2605 tail certificates in 16 x8
Lean modules, using original 618-node real exponential receipts and
small exact rational 128th-power/39th-power checks.
All numerical claims must be Lean certified before use.
"""
from pathlib import Path
import json
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_HARDCLOSE_20261201_1655')
c=json.loads((D/'K5000_BLOCK_OPTIMAL_128_CANDIDATE.json').read_text())
d=json.loads((D/'K5000_BLOCK_448_CANDIDATE.json').read_text())
idx=c['original_node_indices']
assert len(idx)==129 and len(c['eps_int'])==128
for block in range(16):
    selected=idx[block*8:(block+1)*8]
    imports='import TailBlock5000Core\n'+''.join(
        f'import RealNodePair_{group:03d}\n'
        for group in sorted({i//8 for i in selected})
    )
    s=imports+'''/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000

'''
    for orig_idx in selected:
        qi=d['q_high'][orig_idx];b=d['B_int'][orig_idx];den=d['D_int'][orig_idx];E=d['eps_int'][orig_idx]
        qArgs = 'hBlock hInv' if b!=1 else '(by simpa only [Nat.cast_one] using hBlock)\n       (by simpa only [Nat.cast_ofNat] using hInv)'
        qFinal = 'hRest' if b!=1 and block!=11 else '(by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest)'
        s+=f'''
/-- Real CM Fourier tail at original node {orig_idx};
rational bracket qHigh/S, block b={b}, inv denominator d={den}. -/
theorem certified_tail_node_{orig_idx:03d} :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode {orig_idx})) 5001 ≤
     ({E}:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := (({qi}:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode {orig_idx}) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_{orig_idx:03d}).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ ({b}:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ ({den}:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * (({b}:ℝ)/1000000000000)^39 *
        (5001*({den}:ℝ)+({den}:ℝ)^2) ≤
      ({E}:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r {b} {den}
    hr0 hr1 {qArgs}
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode {orig_idx})) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans {qFinal})

#print axioms certified_tail_node_{orig_idx:03d}
'''
    s+='end GPT6HardClose\n'
    path=D/f'K5000TailNodes_{block:02d}.lean'
    path.write_text(s)
    print('SHARD',block,'NODES',selected,'BYTES',len(s),flush=True)
(D/'K5000TAILNODE_MANIFEST.json').write_text(json.dumps({'status':'Untrusted proposals; Lean must independently verify every node','index_list':idx[:-1],'shards':16,'nodes':128},indent=2)+'\n')
