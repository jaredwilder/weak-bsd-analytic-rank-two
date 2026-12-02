#!/usr/bin/env python3
"""Actual E2605 real exp(-C*t) interval inequalities, all 129 nodes
selected from original 618-node Lean-replayed genuine q certificates.
No Python data admitted as theorems without Lean.
"""
from pathlib import Path
import json
from fractions import Fraction as Q
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_HARDCLOSE_20261201_1655')
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
candidate=json.loads((D/'K5000_BLOCK_OPTIMAL_128_CANDIDATE.json').read_text())
dall=json.loads((D/'K5000_BLOCK_448_CANDIDATE.json').read_text())
indices=candidate['original_node_indices']
g={}
exec((ROOT/'Fearless2605Interval.py').read_text().split('T=S;pl,pu')[0],g)
S=g['S']
assert len(indices)==129
q={}
for idx in indices:
    t=Q(dall['cells'][idx][0] if idx<448 else dall['cells'][-1][1],S)
    low=g['expneg'](g['cu']*t)[0]
    high=dall['q_high'][idx]
    assert 0<low<=high<S
    q[idx]=(low,high)
for block in range(17):
    nodes=indices[block*8:(block+1)*8]
    if not nodes:continue
    s='import K5000Grid128\n'+''.join(
       f'import RealNodePair_{chunk:03d}\n' for chunk in sorted({x//8 for x in nodes}))
    s+='''/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000

'''
    for j in range(block*8,min((block+1)*8,129)):
        idx=indices[j];lo,hi=q[idx]
        s+=f'''
theorem k5_real_q_node_{j:03d} :
    (({lo}:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node {j}) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node {j}) ≤
      (({hi}:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index {j} = {idx} := by decide
  change (({lo}:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index {j})) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index {j})) ≤
      (({hi}:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_{idx:03d}).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_{j:03d}
'''
    s+='end GPT6HardClose\n'
    (D/f'K5000QNodes_{block:02d}.lean').write_text(s)
    print('SHARD',block,'COUNT',len(nodes),'ORIGINAL',nodes,flush=True)
(D/'K5000_QNODES_MANIFEST.json').write_text(json.dumps({'nodes_original_indices':indices,'q_lohi':[q[x] for x in indices],'status':'Data untrusted; Lean q theorem replay required'},separators=(',',':'))+'\n')
