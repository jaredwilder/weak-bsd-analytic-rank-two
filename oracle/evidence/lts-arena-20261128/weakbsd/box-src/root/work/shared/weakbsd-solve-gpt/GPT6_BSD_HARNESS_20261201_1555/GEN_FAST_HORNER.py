#!/usr/bin/env python3
"""Emit untrusted 71679-sparse CM coefficient data and 21 Lean integer
Horner checks. Pure Python proposes; only Lean decide proofs certify.
"""
from pathlib import Path
from fractions import Fraction as Q
import json
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_BSD_HARNESS_20261201_1555'
payload=json.loads((D/'SHORT_GRID_CANDIDATE_71679.json').read_text())
K=payload['K'];S=payload['S'];rows=payload['cells']
assert K==71679 and len(rows)==21
g={}
exec((ROOT/'Fearless2605Interval.py').read_text().split('T=S;pl,pu')[0],g)
pos=[(n,v) for n,v in g['pos'] if n<=K]
neg=[(n,v) for n,v in g['neg'] if n<=K]
assert len(pos)==3301 and len(neg)==3268
def ws(terms):
    return [(v,terms[i+1][0]-n if i+1<len(terms) else 0)
            for i,(n,v) in enumerate(terms)]
def lean_pairs(L):
    return ','.join(f'({a},{b})' for a,b in L)
data='''import GapEncoding
/-! UNTRUSTED original squarefree-CM Fourier CSV truncated to 71679.
These 6569 pair weights are NOT accepted as equal to actual elliptic
coefficients until formally checked. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
def FastCertificateS : ℕ := 100000000000000000000000000000000000
def fastPosHornerWeights : List (ℕ × ℕ) := ['''+lean_pairs(ws(pos))+''']
def fastNegHornerWeights : List (ℕ × ℕ) := ['''+lean_pairs(ws(neg))+''']
end GPT6FastHarness
'''
(D/'FastCMHornerData71679.lean').write_text(data)
for i,(a,b,pp,nn,*_) in enumerate(rows):
    qr=g['expneg'](g['cu']*Q(b,S))[0]
    ql=g['expneg'](g['cl']*Q(a,S))[1]
    assert g['poly'](pos,qr,False)==pp,(i,'pos')
    assert g['poly'](neg,ql,True)==nn,(i,'neg')
    code=f'''import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel {i:02d}, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_{i:02d}_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS {qr} 1 fastPosHornerWeights =
      (shortCell {i}).p.toNat := by decide
theorem fast_panel_{i:02d}_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS {ql} 9 fastNegHornerWeights =
      (shortCell {i}).n.toNat := by decide
#print axioms fast_panel_{i:02d}_positive_integer_exact
#print axioms fast_panel_{i:02d}_negative_integer_exact
end GPT6FastHarness
'''
    (D/f'FastHorner71679_{i:02d}.lean').write_text(code)
print('OUTPUT',len(data),'data-bytes, 21 Lean integer interval receipts, first',len(pos),'pos,last',len(neg),'neg',flush=True)
