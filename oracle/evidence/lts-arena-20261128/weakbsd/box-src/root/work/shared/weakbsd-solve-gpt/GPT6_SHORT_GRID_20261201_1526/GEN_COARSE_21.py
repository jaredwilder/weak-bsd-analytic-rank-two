#!/usr/bin/env python3
"""Generate 21 Lean kernel-checkable first/last Fourier integer endpoints.

Trusted: LEAN proofs, never Python. This generator checks input rows
against independent original Python arithmetic but emits decidable
propositions; no generated proof uses native_decide or sorry.
"""
from pathlib import Path
import re
from fractions import Fraction as Q
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_SHORT_GRID_20261201_1526')
ss=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535/CoarseWitness21.lean').read_text()
rows=[tuple(map(int,m)) for m in re.findall(
    r'⟨(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+)⟩',ss)]
assert len(rows)==21
g={}
exec(Path('/root/work/shared/weakbsd-solve-gpt/Fearless2605Interval.py').read_text().split('T=S;pl,pu')[0],g)
S=g['S']; pos=g['pos']; neg=g['neg']
assert len(pos)==4539 and len(neg)==4494
def ws(terms):
    return [(v,terms[i+1][0]-n if i+1<len(terms) else 0)
            for i,(n,v) in enumerate(terms)]
pws=ws(pos); nws=ws(neg)
def tolean(L):return ','.join(f'({a},{b})' for a,b in L)
data='''import GapEncoding
/-! REAL source-data encoding: original 9,033 nonzero integer weights,
UNTRUSTED until independently checked against true one-dimensional
CM elliptic coefficients. Pair values are input data, not axioms. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
def CertificateS : ℕ := 100000000000000000000000000000000000
def posHornerWeights : List (ℕ × ℕ) := ['''+tolean(pws)+''']
def negHornerWeights : List (ℕ × ℕ) := ['''+tolean(nws)+''']
end GPT6ShortGrid
'''
(D/'CMHornerData.lean').write_text(data)
for i,(a,b,pp,nn,*_) in enumerate(rows):
    qr=g['expneg'](g['cu']*Q(b,S))[0]
    ql=g['expneg'](g['cl']*Q(a,S))[1]
    pl=g['poly'](pos,qr,False)
    nu=g['poly'](neg,ql,True)
    assert pl==pp and nu==nn,(i,pl-pp,nu-nn)
    lean=f'''import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel {i}: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_{i:02d}_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS {qr} 1 posHornerWeights =
      (GPT6Adaptive21.cell {i}).p.toNat := by decide
theorem coarse_panel_{i:02d}_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS {ql} 9 negHornerWeights =
      (GPT6Adaptive21.cell {i}).n.toNat := by decide
#print axioms coarse_panel_{i:02d}_positive_integer_exact
#print axioms coarse_panel_{i:02d}_negative_integer_exact
end GPT6ShortGrid
'''
    (D/f'CoarseHorner_{i:02d}.lean').write_text(lean)
print('OUTPUT DATA source bytes',len(data),'21 receipts generated')
print('first qLowRight/qHighLeft',(g['expneg'](g['cu']*Q(rows[0][1],S))[0],g['expneg'](g['cl']*Q(rows[0][0],S))[1]))
print('last qLowRight/qHighLeft',(g['expneg'](g['cu']*Q(rows[20][1],S))[0],g['expneg'](g['cl']*Q(rows[20][0],S))[1]))
