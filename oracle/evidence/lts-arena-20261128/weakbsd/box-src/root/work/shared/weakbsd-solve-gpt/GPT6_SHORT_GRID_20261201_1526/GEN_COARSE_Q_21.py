#!/usr/bin/env python3
"""Emit 21 ACTUAL real exponential endpoint bound Lean proofs.
Integer q inputs are untrusted; Lean imports the team's 618 genuine
real exp/log endpoint theorems and proves the exact coarse-node match.
"""
import re
from pathlib import Path
from fractions import Fraction as Q
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_SHORT_GRID_20261201_1526')
txt=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535/CoarseWitness21.lean').read_text()
delta=list(map(int,re.search(r'def deltas : List ℕ := \[([^\]]+)\]',txt).group(1).split(',')))
idx=[0]
for x in delta:idx.append(idx[-1]+x)
assert len(idx)==22 and idx[-1]==456
g={}
exec(Path('/root/work/shared/weakbsd-solve-gpt/Fearless2605Interval.py').read_text().split('T=S;pl,pu')[0],g)
S=g['S']
rows=[tuple(map(int,m)) for m in re.findall(
    r'⟨(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+)⟩',txt)]
assert len(rows)==21
for i,(a,b,pp,nn,*_) in enumerate(rows):
    left=idx[i];right=idx[i+1]
    qRightLower=g['expneg'](g['cu']*Q(b,S))[0]
    qLeftUpper=g['expneg'](g['cl']*Q(a,S))[1]
    src=f'''import CMHornerData
import CoarseHorner_{i:02d}
import CoarseWitness21
import RealNodePair_{left//8:03d}
import RealNodePair_{right//8:03d}
/-! KERNEL-certified true REAL exp endpoint brackets for the original
coarse signed Fourier panel {i}, original node indices {left} and {right}.
The rational bounds are exactly the input integers of CoarseHorner_{i:02d}. -/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
theorem coarse_panel_{i:02d}_real_exponential_brackets :
    (({qLeftUpper}:ℕ):ℝ)/CertificateS ≥
        FearlessSeriesBracket.q FearlessExplicit2605.C (node {i}) ∧
    (({qRightLower}:ℕ):ℝ)/CertificateS ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (node ({i}+1)) := by
  constructor
  · have hIndex : idx {i}={left} := by decide
    change FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx {i})) ≤ _
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_{left:03d}).2.2.2
    simpa [CertificateS] using h
  · have hIndex : idx ({i}+1)={right} := by decide
    change _ ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx ({i}+1)))
    rw [hIndex]
    have h := (GPT6WitnessBridge.real_node_pair_{right:03d}).2.2.1
    simpa [CertificateS] using h
#print axioms coarse_panel_{i:02d}_real_exponential_brackets
end GPT6ShortGrid
'''
    (D/f'CoarseQReal_{i:02d}.lean').write_text(src)
print('OUTPUT 21 actual real q endpoint pair proof files; original indices',idx)
