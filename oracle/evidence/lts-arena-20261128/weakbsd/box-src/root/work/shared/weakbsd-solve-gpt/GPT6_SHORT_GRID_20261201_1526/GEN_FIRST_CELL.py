#!/usr/bin/env python3
"""Emit checked Lean obligations for ORIGINAL E2605 signed first panel.

Python computations are UNTRUSTED inputs. The Lean kernel must prove
the exact 9,033-term sparse integer equalities by reduction; if it
cannot, nothing is certified. Original FearlessGridWitness rows are
unchanged. This is the first pilot towards 383 original panel proofs.
"""
import re
from pathlib import Path
src=Path("/root/work/shared/weakbsd-solve-gpt/Fearless2605Interval.py").read_text()
g={}
exec(src.split('T=S;pl,pu')[0],g)
S=g['S']; pos=g['pos']; neg=g['neg']; Q=g['Q']
qs0=g['expneg'](g['cl']*Q(1))[1]
qs1=g['expneg'](g['cu']*Q(102,100))[0]
def ws(terms):
    return [(v,terms[i+1][0]-n if i+1<len(terms) else 0)
            for i,(n,v) in enumerate(terms)]
pws=ws(pos); nws=ws(neg)
assert len(pos)==4539 and len(neg)==4494
pl=g['poly'](pos,qs1,False); nu=g['poly'](neg,qs0,True)
s=Path("/root/work/shared/weakbsd-solve-gpt/FearlessGridWitness.lean").read_text()
rows=[tuple(map(int,m)) for m in re.findall(
    r'⟨(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+)⟩',s)]
assert len(rows)==617 and pl==rows[0][2] and nu==rows[0][3]
data=lambda pairs: ','.join(f'({a},{b})' for a,b in pairs)
lean=f'''import GapEncoding
/-! Untrusted external coefficients are reduced by kernel in this
module. These numeric statements must be checked with by decide,
and do NOT yet assert full actual coefficient matching or BSD. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
private def S : ℕ := 100000000000000000000000000000000000
private def posW : List (ℕ × ℕ) := [{data(pws)}]
private def negW : List (ℕ × ℕ) := [{data(nws)}]
private def rightQlo : ℕ := {qs1}
private def leftQhi : ℕ := {qs0}
theorem first_actual_row_positive_fixedpoint_exact :
    GPT6FixedPoint.sparseNodeLower S rightQlo 1 posW =
      {pl} := by decide
theorem first_actual_row_negative_fixedpoint_exact :
    GPT6FixedPoint.sparseNodeUpper S leftQhi 9 negW =
      {nu} := by decide
#print axioms first_actual_row_positive_fixedpoint_exact
#print axioms first_actual_row_negative_fixedpoint_exact
end GPT6ShortGrid
'''
out=Path("/root/work/shared/weakbsd-solve-gpt/GPT6_SHORT_GRID_20261201_1526/FirstCellHorner.lean")
out.write_text(lean)
print('OUTPUT',out,'bytes',out.stat().st_size)
print('FIRST_ROW',pl,nu,'qLeftUpper',qs0,'qRightLower',qs1)
