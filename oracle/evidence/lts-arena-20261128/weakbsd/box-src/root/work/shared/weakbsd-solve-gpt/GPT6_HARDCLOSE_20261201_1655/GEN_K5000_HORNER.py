#!/usr/bin/env python3
"""Build full exact integer Horner certificates for all 128 REAL E2605
K5000 adaptively weighted panels. Untrusted Python-generated p/n values
are checked (by Lean kernel) against true specified 258+269 sparse
coefficient polynomial lists, with exact outward integer floor/ceil.
Need genuine polynomial coefficient identity separately, not assumed.
"""
from pathlib import Path
from fractions import Fraction as Q
import json
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_HARDCLOSE_20261201_1655'
data=json.loads((D/'K5000_BLOCK_OPTIMAL_128_CANDIDATE.json').read_text())
dall=json.loads((D/'K5000_BLOCK_448_CANDIDATE.json').read_text())
nodes=data['original_node_indices']
cells=data['cells']
assert len(nodes)==129 and len(cells)==128 and data['K']==5000
g={}
exec((ROOT/'Fearless2605Interval.py').read_text().split('T=S;pl,pu')[0],g)
S=g['S']
pos=[(n,v) for n,v in g['pos'] if n<=5000]
neg=[(n,v) for n,v in g['neg'] if n<=5000]
assert len(pos)==258 and len(neg)==269
assert pos[0][0]==1 and neg[0][0]==9
def wt(terms):
    return [(v,terms[i+1][0]-n if i+1<len(terms) else 0)
            for i,(n,v) in enumerate(terms)]
def mkterm(a):return ','.join(f'({x},{y})' for x,y in a)
pws=wt(pos);nws=wt(neg)
src='''import K5000Grid128
import GapEncoding
/-! Untrusted proposed 258 positive and 269 negative NONZERO Gaussian
CM values for n<=5000. They are NOT proofs of actual elliptic
coefficients until verified in the separately compiled coefficient
shards. Their exact integer sparse-Horner evaluations are proved
per-cell by K5000Horner_i. No numerical axioms. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
def k5PosWeights : List (ℕ × ℕ) := ['''+mkterm(pws)+''']
def k5NegWeights : List (ℕ × ℕ) := ['''+mkterm(nws)+''']
def k5PosPairs : List (ℕ × ℕ) :=
    GPT6FixedPoint.decodeGaps 1 k5PosWeights
def k5NegPairs : List (ℕ × ℕ) :=
    GPT6FixedPoint.decodeGaps 9 k5NegWeights
def k5CoefficientScale : ℕ := 100000000000000000000000000000000000
theorem k5CoefficientScale_eq_original :
    (k5CoefficientScale:ℤ) = FearlessGridWitness.S := by decide
theorem k5PosCount : k5PosPairs.length = 258 := by decide
theorem k5NegCount : k5NegPairs.length = 269 := by decide
#print axioms k5PosCount
#print axioms k5NegCount
end GPT6HardClose
'''
(D/'K5000HornerData.lean').write_text(src)
qLo={}
for index in nodes:
    t=Q(dall['cells'][index][0] if index<448 else dall['cells'][-1][1],S)
    qLo[index]=g['expneg'](g['cu']*t)[0]
for k in range(128):
    i,j=nodes[k:k+2]
    qh=dall['q_high'][i]
    ql=qLo[j]
    v=cells[k]
    assert g['poly'](pos,ql,False)==v[2],(k,'pos',ql)
    assert g['poly'](neg,qh,True)==v[3],(k,'neg',qh)
    if k%16==0:print('panel verified',k,'from node',i,'to',j,flush=True)
for block in range(16):
    code='''import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
'''
    for k in range(block*8,(block+1)*8):
        i,j=nodes[k:k+2]
        code+=f'''
theorem k5_panel_{k:03d}_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        {qLo[j]} 1 k5PosWeights =
       (k5Cell {k}).p.toNat := by decide
theorem k5_panel_{k:03d}_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        {dall['q_high'][i]} 9 k5NegWeights =
       (k5Cell {k}).n.toNat := by decide
#print axioms k5_panel_{k:03d}_pos_exact
#print axioms k5_panel_{k:03d}_neg_exact
'''
    code+='end GPT6HardClose\n'
    (D/f'K5000Horner_{block:02d}.lean').write_text(code)
print('OUTPUT DATA_BYTES',len(src),'MODULES',16,'INDIVIDUAL CHECKS',256,'POS',len(pos),'NEG',len(neg))
