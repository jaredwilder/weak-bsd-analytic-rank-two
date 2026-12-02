#!/usr/bin/env python3
"""UNTRUSTED proposal generator for 71679-term E2605 actual 21-panel proof.
All external Python values require Lean kernel verification. No axiom injection.
Original grid indices and certified real endpoints unchanged.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib, json, re, time
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_BSD_HARNESS_20261201_1555'
old=ROOT/'GPT6_CLOSURE_HARNESS_20261201_1535/CoarseWitness21.lean'
ss=old.read_text()
rows=[tuple(map(int,m)) for m in re.findall(r'⟨(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+)⟩',ss)]
assert len(rows)==21
g={}
exec((ROOT/'Fearless2605Interval.py').read_text().split('T=S;pl,pu')[0],g)
S=g['S'];K=71679
pos=[(n,v) for n,v in g['pos'] if n<=K]
neg=[(n,v) for n,v in g['neg'] if n<=K]
assert len(pos)>2000 and len(neg)>2000
new=[]
t0=time.monotonic()
for i,(a,b,op,on,l,u,od) in enumerate(rows):
    qr=g['expneg'](g['cu']*Q(b,S))[0]
    ql=g['expneg'](g['cl']*Q(a,S))[1]
    pp=g['poly'](pos,qr,False)
    nn=g['poly'](neg,ql,True)
    fp=pp-nn-S//10000
    d=(b-a)*fp*(l if fp>=0 else u)//(S*S)
    new.append((a,b,pp,nn,l,u,d))
    print('panel',i,'old',od/S,'new',d/S,'margin', (d-od)/S,flush=True)
margin=sum(v[6] for v in new)
assert margin>0,margin
print('VERIFIED_EXTERNAL_CANDIDATE','K',K,'POS_NONZERO',len(pos),'NEG_NONZERO',len(neg),'PANEL_COUNT',len(new),'TOTAL_LOWER',margin/S,'RUN_SEC',time.monotonic()-t0,flush=True)
payload={'source_original_sha256':hashlib.sha256(ss.encode()).hexdigest(),'generator':'BUILD_SHORT_GRID.py','status':'UNTRUSTED CANDIDATE: Lean proofs required','S':S,'K':K,'pos_count':len(pos),'neg_count':len(neg),'positive_total_int':margin,'cells':[list(z) for z in new]}
(D/'SHORT_GRID_CANDIDATE_71679.json').write_text(json.dumps(payload,separators=(',',':'))+'\n')
# Every proposed cell is a decidable statement to be checked by Lean;
# these integer witnesses are NEVER proof assumptions.
src='''import CoarseWitness21
/-! Fast 71679-term proposed cells. Python input is UNTRUSTED and
must pass Lean exact integer verification; the original exp/log nodes
and intervals are unchanged. -/
namespace GPT6FastHarness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def shortCells : List FearlessGridWitness.Cell := [
'''+',\n'.join('  ⟨'+','.join(str(x) for x in z)+'⟩' for z in new)+''']
theorem shortCells_length : shortCells.length = 21 := by decide
theorem shortCells_all_valid : ∀ c ∈ shortCells, FearlessGridWitness.valid c := by decide
def shortCell (i : ℕ) : FearlessGridWitness.Cell := shortCells.getD i default
theorem shortCell_valid (i : ℕ) (hi : i < 21) : FearlessGridWitness.valid (shortCell i) := by
  have hh : i < shortCells.length := by simpa [shortCells_length] using hi
  unfold shortCell
  rw [List.getD_eq_getElem _ _ hh]
  exact shortCells_all_valid _ (List.getElem_mem hh)
theorem shortCell_endpoints_and_logs_same (i:ℕ) (hi:i<21) :
    (shortCell i).a = (GPT6Adaptive21.cell i).a ∧
    (shortCell i).b = (GPT6Adaptive21.cell i).b ∧
    (shortCell i).l = (GPT6Adaptive21.cell i).l ∧
    (shortCell i).u = (GPT6Adaptive21.cell i).u := by
  interval_cases i <;> decide
theorem shortCells_total_int :
    (∑ i ∈ Finset.range 21, (shortCell i).d) = '''+str(margin)+''' := by decide
theorem shortCells_positive :
    (0:ℤ) < ∑ i ∈ Finset.range 21, (shortCell i).d := by
  rw [shortCells_total_int]
  norm_num
#print axioms shortCells_all_valid
#print axioms shortCell_endpoints_and_logs_same
#print axioms shortCells_positive
end GPT6FastHarness
'''
(D/'FastGrid71679.lean').write_text(src)
print('OUTPUT',D/'FastGrid71679.lean','bytes',len(src),flush=True)
