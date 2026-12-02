#!/usr/bin/env python3
"""Combine 21 independently kernel-certified integer Horner + true
real q endpoint receipts into one all-coarse-panels theorem.
This generator's role is only boilerplate, not trusted evidence.
"""
from pathlib import Path
from fractions import Fraction as Q
import re
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_SHORT_GRID_20261201_1526')
txt=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535/CoarseWitness21.lean').read_text()
rows=[tuple(map(int,m)) for m in re.findall(
    r'⟨(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+)⟩',txt)]
assert len(rows)==21
g={}
exec(Path('/root/work/shared/weakbsd-solve-gpt/Fearless2605Interval.py').read_text().split('T=S;pl,pu')[0],g)
S=g['S']
rq=[g['expneg'](g['cu']*Q(r[1],S))[0] for r in rows]
lq=[g['expneg'](g['cl']*Q(r[0],S))[1] for r in rows]
src='''import CMHornerData
import CoarseWitness21
'''+''.join(f'import CoarseQReal_{i:02d}\n' for i in range(21))+'''/-! All 21 TRUE real q bounds and EXACT original positive/negative
integer Horner receipts in a single fully checked theorem. -/
namespace GPT6ShortGrid
open GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def coarseRightQLower (k:ℕ) : ℕ :=
  ('''+str(rq).replace(' ','')+''').getD k 0
def coarseLeftQUpper (k:ℕ) : ℕ :=
  ('''+str(lq).replace(' ','')+''').getD k 0

theorem all_21_original_signed_numeric_and_real_q_receipts
    (k:ℕ) (hk:k<21) :
    GPT6FixedPoint.sparseNodeLower CertificateS
       (coarseRightQLower k) 1 posHornerWeights =
         (cell k).p.toNat ∧
    GPT6FixedPoint.sparseNodeUpper CertificateS
       (coarseLeftQUpper k) 9 negHornerWeights =
         (cell k).n.toNat ∧
    ((coarseLeftQUpper k:ℝ)/CertificateS ≥
       FearlessSeriesBracket.q FearlessExplicit2605.C (node k)) ∧
    ((coarseRightQLower k:ℝ)/CertificateS ≤
       FearlessSeriesBracket.q FearlessExplicit2605.C (node (k+1))) := by
  interval_cases k
'''
for i in range(21):
    src+=f'  · exact ⟨coarse_panel_{i:02d}_positive_integer_exact, coarse_panel_{i:02d}_negative_integer_exact, coarse_panel_{i:02d}_real_exponential_brackets⟩\n'
src+='''#print axioms all_21_original_signed_numeric_and_real_q_receipts
end GPT6ShortGrid
'''
out=D/'CoarseAllNumericAndRealQ.lean'
out.write_text(src)
print('OUTPUT',out,'bytes',out.stat().st_size)
