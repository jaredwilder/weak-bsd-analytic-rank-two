#!/usr/bin/env python3
"""Generate full Lean/Mathlib certificates for the exact ORIGINAL 618
E2605 exponential q brackets from the 617-panel numerical witness.
Every actual analytic inequality comes from one-sided alternating Taylor,
and all node arithmetic is checked by Lean kernel via norm_num.
Source numbers from previously independently audited exp_nodes_sharp.json.
"""
from pathlib import Path
import json
D=Path('/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201')
z=json.loads((D/'exp_nodes_sharp.json').read_text())
R=z['records'];S=z['S']
assert len(R)==618 and z['certifiable']==618 and all(r['base_valid'] and r['endpoint_valid'] for r in R)
CHUNK=8
files=[]
for block in range((len(R)+CHUNK-1)//CHUNK):
  rr=R[block*CHUNK:(block+1)*CHUNK]
  name=f'ExpReceipt_{block:03}'
  p=D/(name+'.lean')
  code=[
    'import RationalExpSharpQBounds',
    '/-! ORIGINAL E2605 exponential q intervals, without extra Taylor error.',
    f'    Chunk {block}, nodes {rr[0]["idx"]} through {rr[-1]["idx"]}.',
    '    Each true real exp(-C*t) bracket is justified by a rational',
    '    alternating-Taylor certificate and fixedpoint squaring proof.',
    '    Every rational node comparison is proved, never assumed.',
    '-/',
    'namespace GPT6WitnessBridge',
    'set_option maxHeartbeats 100000000',
    'set_option maxRecDepth 20000',
    '']
  for r in rr:
    i,t,k,a,b,ql,qh=(r[q] for q in (
      'idx','t_num','k','a','b','original_qlo','original_qhi'))
    ttext=f'({t}/{S}:ℚ)'
    atext=f'({a}/{S}:ℚ)'
    btext=f'({b}/{S}:ℚ)'
    ltext=f'({ql}/{S}:ℚ)'
    htext=f'({qh}/{S}:ℚ)'
    code.extend([
      f'theorem exp_receipt_node_{i:03} :',
      f'    ValidExpSharpQNode {ttext} {atext} {btext} {k} ∧',
      f'    {ltext} ≤ {atext} ^ (2^{k}) ∧',
      f'    {btext} ^ (2^{k}) ≤ {htext} := by',
      '  constructor',
      '  · norm_num [ValidExpSharpQNode, cLowerQ, cUpperQ,',
      '      expTaylor34Q, expTaylor33Q, Finset.sum_range_succ]',
      '  · constructor <;> norm_num',
      '',
      f'theorem exp_actual_node_{i:03} :',
      f'    ((({ql}:ℚ)/{S}:ℚ):ℝ) ≤',
      f'      (FearlessSeriesBracket.q FearlessExplicit2605.C (({ttext}):ℝ)) ∧',
      f'    (FearlessSeriesBracket.q FearlessExplicit2605.C (({ttext}):ℝ)) ≤',
      f'      ((({qh}:ℚ)/{S}:ℚ):ℝ) := by',
      f'  have h := exp_receipt_node_{i:03}',
      '  have r := validExpSharpQNode_interval_sound',
      f'    {ttext} {atext} {btext} {ltext} {htext} {k}',
      '    h.1 ⟨h.2.1,h.2.2⟩',
      '  exact r',
      ''])
    # NOTE: actual theorem type above uses Rat comparators in REAL positions
    # because coerces via expected type; parser check in pilot.
  for r in rr:
    code.extend([f'#print axioms exp_receipt_node_{r["idx"]:03}',
                 f'#print axioms exp_actual_node_{r["idx"]:03}'])
  code.append('end GPT6WitnessBridge')
  p.write_text('\n'.join(code)+'\n')
  files.append(str(p))
(D/'exp_receipts_files.json').write_text(json.dumps(files,indent=2))
print('GENERATED',len(files),'source files, count',len(R),
      'original arithmetic certificates: all 618 checked externally, awaiting Lean',flush=True)
