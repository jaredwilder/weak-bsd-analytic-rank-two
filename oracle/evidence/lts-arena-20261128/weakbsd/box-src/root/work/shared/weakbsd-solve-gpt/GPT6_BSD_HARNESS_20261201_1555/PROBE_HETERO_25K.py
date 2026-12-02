#!/usr/bin/env python3
"""Find an actual >0 variable-EPS panel grid using K25000.
No source data or proof depends on this Python result until Lean checks it.
"""
import json
from pathlib import Path
from fractions import Fraction as Q
import hashlib
S=10**35;K=25000
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_BSD_HARNESS_20261201_1555'
g={};exec((ROOT/'Fearless2605Interval.py').read_text().split('T=S;pl,pu')[0],g)
pos=[(n,v) for n,v in g['pos'] if n<=K]
neg=[(n,v) for n,v in g['neg'] if n<=K]
original=json.loads((ROOT/'FearlessGridWitness.json').read_text())['rows']
coarse=json.loads((ROOT/'GPT6_CLOSURE_HARNESS_20261201_1535/coarse_grid_candidate.json').read_text())['cells']
assert len(original)==617 and len(coarse)==21
def calc(v,eps_int):
    a,b,p,n,l,u,d=v
    qr=g['expneg'](g['cu']*Q(b,S))[0]
    ql=g['expneg'](g['cl']*Q(a,S))[1]
    pp=g['poly'](pos,qr,False)
    nn=g['poly'](neg,ql,True)
    fp=pp-nn-eps_int
    dd=(b-a)*fp*(l if fp>=0 else u)//(S*S)
    return [a,b,pp,nn,l,u,dd]
rows=[calc(row,10000*S) for row in original[:52]]
rows+= [calc(row,S//10000) for row in coarse[1:]]
assert len(rows)==72
margins={'oldFirstCoarse':coarse[0][6]/S,'newEarly52':sum(x[6] for x in rows[:52])/S,'oldOther20':sum(x[6] for x in coarse[1:])/S,'newOther20':sum(x[6] for x in rows[52:])/S,'total':sum(x[6] for x in rows)/S}
print('MARGINS',margins,flush=True)
print('SHORTEST ACTUAL CUT K25000',len(rows),'cells')
print('EARLY FIRST10',[(i,x[6]/S) for i,x in enumerate(rows[:10])])
payload={'status':'UNTRUSTED numerical feasibility; Lean proofs required','K':K,'S':S,'eps_early':10000*S,'eps_late':S//10000,'early_original_cells':52,'late_coarse_cells':20,'panels':rows,'margin_integer':sum(x[6] for x in rows),'margins':margins}
(D/'HYBRID_25K_CANDIDATE.json').write_text(json.dumps(payload,separators=(',',':'))+'\n')
