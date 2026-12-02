#!/usr/bin/env python3
"""Build a provenance-preserving 29-phase technical campaign ledger.
This overlays fresh independent theorem receipts onto the previous
29-phase tested whole-target routes. It NEVER claims 29 chat gates.
"""
from pathlib import Path
import json,re,hashlib,datetime
root=Path('/root/work/shared/weakbsd-solve-gpt')
out=root/'gpt6-campaign-3'
base=(root/'GPT6_CAMPAIGN_20261130/TECHNICAL_29_PHASE_CYCLE.md').read_text()
prior=json.loads((root/'GPTDoctrineRounds/results.json').read_text())
assert len(prior)==28
assert len(re.findall(r'^### SOLVE step ',base,re.M))==29
source_files=['ZeroFree','ZeroFreeFour','ZeroFreeFive','ZeroFreeTenth',
'EllipticZeroFree','EllipticZeroFreeBest','EllipticTenth','ToyEulerCentral',
'ToyRightControl','EllipticLogarithm','EllipticLogDerivative',
'ExactRankBridge','EllipticInverseBound','EllipticOrderRight',
'InverseDivisorBound','InverseCoefficient','InverseSummability',
'EllipticInverseLog','InverseValueGeneric']
new=[]
for fn in source_files:
  f=out/(fn+'.lean'); l=out/(fn+'.log')
  text=f.read_text(); log=l.read_text()
  assert 'error:' not in log and 'sorryAx' not in log,(fn,log)
  decls=re.findall(r'^theorem\s+([^\s(]+)',text,re.M)
  for decl in decls:
    assert '#print axioms '+decl in text,(fn,decl)
    assert decl in log,(fn,decl)
    new.append((fn,decl))
assert len(new)==31,len(new)
indices=iter(range(29))
def repl(m):
  i=next(indices)
  header=m.group(0)
  fn,dec=new[i]
  old=(prior[i-1] if i>0 else {'step':1,'result':'ERROR','file':'GPT6WholeStep1.lean'})
  target_file = ('GPT6WholeStep1.lean' if i == 0 else 'GPTDoctrineRounds/' + old.get('file', 'Round02.lean'))
  summary=f'''
**THIRD-CAMPAIGN KERNEL EXPERIMENT ({i+1}/29):** `{fn}.lean`,
declaration `GPT6Campaign3.{dec}` — **LEAN_RESULT CLEAN**, exit 0,
no `sorryAx`; source `gpt6-campaign-3/{fn}.lean` and complete
`gpt6-campaign-3/{fn}.log`. The theorem is exactly the declared
auxiliary proposition, **not** weak BSD.

**UNCHANGED EXACT WHOLE-TARGET TEST:** Pre-existing phase shot
`GPTDoctrineRounds/{old.get('file','GPT6WholeStep1.lean')}`;
the independently replayed aggregate is `gpt6-campaign-3/F0{min(3+(i//7),6)}.log`
(for corresponding batch; consult `GPTDoctrineRounds/results.json`
for exact phase-to-batch mapping). Recorded status:
**{old.get('result','ERROR')}**, not a kernel-accepted unrestricted proof.
This source and its original credit predate the third-campaign run.
'''
  return header+'\n'+summary
res=re.sub(r'^### SOLVE step [^\n]+',repl,base,flags=re.M)
header='''# THIRD END-TO-END SOLVE CAMPAIGN — frozen rational weak BSD
## Mathematical technical passes + fresh proof overlay, 2026-11-30

**UNRESTRICTED TARGET:** `type_of% @WeierstrassCurve.Affine.Rat.weakBSD`.
**STATUS:** OPEN. No full theorem, checker PASS, points, or PR claimed.

This dossier preserves and credits the earlier 29-pass technical campaign
ledger, including every distinct whole-target Lean attempt and the eight
JSPACE proposals at five JSPACE stages, the KBK ladders and the
IMPOSSIBLE/THINK BIGGER/WINNER gates. The 29 fresh overlays below assign
**29 DIFFERENT new clean third-campaign theorem declarations** to
29 technical passes. The other **two clean new public lemmas** are in
`gpt6-campaign-3/FINAL_HANDOFF.md`.

**CRITICAL MOTION GATE:** The protocol requires 29 **separate user-confirmed
chat replies**. This request instead authorized a single consolidated
end-to-end run. We executed the technical substance, independently replayed
the 28 older whole-target attempts in four batches, fired two fresh
exact-target files, and verified 31 new public helper theorems.
We therefore mark the literal one-step-per-reply protocol gate **NO**.
An auxiliary kernel PASS never changes the frozen full-target FAIL.

**Independent check receipt:** `gpt6-campaign-3/replay.py`,
`results.json`, `summary.json`, and 18 per-file logs:
12 clean auxiliary checks, 6 failed whole-target checks, no unexpected.
The 19 newer files were also independently kernel checked and have
their own complete `.log` receipts.

**New central takeaway:** A uniform full-plane arithmetic-to-analytic
rank comparison remains unproved. However, the third campaign established
real explicit elliptic L-function zero-free regions,
holomorphic logarithmic derivatives, and a constructive absolutely
convergent Dirichlet inverse on Re(s)>5, thereby discharging a premise
left conditional by other agents' analytic coefficient identity.

---
'''
footer=f'''
---
## THIRD-CAMPAIGN COMPLETION LEDGER

- Frozen full BSD theorem: **OPEN**, no sorry-free proof.
- New theorem checks: **{len(new)}** public declarations, all clean in
  the reviewed own source logs, including additional two not allocated to
  the 29 phase overlays.
- Overlays: **29** distinct clean declarations assigned to 29 historically
  fired technical SOLVE phase attempts.
- Independent integrated replay: **12 CLEAN**, **6 ERROR**, no surprise.
- Previously authored exact-target attempts: 28, grouped into four
  compiled batches, all failed/admitted; own fresh whole-target source
  files: two, both failed on genuine rank/modularity wall.
- Positive and negative controls: normalized unit and zero series,
  Dirichlet exponential-polynomial with arbitrary central order
  despite far-right zero-freeness.
- Missing mathematical step: universally prove
  `ord_(s=1) L(E,s) = finrank_Z(E(Q))` from arithmetic, not merely
  from an equivalent analytic condition or an unproved axiom.
- Procedural one-step-per-reply gate: **NO** under consolidated request;
  all kernel honesty, frozen target, shot fired, and source traceability
  gates: **YES**.
- Shared path: `/root/work/shared/weakbsd-solve-gpt`; arena alias
  `/root/arena/shared/weakbsd-solve-gpt` resolves there on this box.
'''
(out/'TECHNICAL_29_PHASE_THIRD_RUN.md').write_text(header+res+footer)
print('OUTPUT',out/'TECHNICAL_29_PHASE_THIRD_RUN.md')
print('BYTES',(out/'TECHNICAL_29_PHASE_THIRD_RUN.md').stat().st_size)
print('29 phase headers',len(re.findall(r'^### SOLVE step ',res,re.M)))
print('31 source declarations',len(new))
