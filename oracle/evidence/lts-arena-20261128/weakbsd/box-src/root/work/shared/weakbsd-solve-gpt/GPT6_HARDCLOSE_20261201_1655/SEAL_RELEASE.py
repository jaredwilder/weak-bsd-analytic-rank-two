#!/usr/bin/env python3
"""Seal complete 124 kernel-audited actual E2605 Lean proof modules,
receipts, generators and all EXACT raw proposals in reproducible ZIP.
The global BSD source is negative control and marked sorryAx; NO
claimed full BSD. No claim GZK proved. Fail closed on any mismatch.
"""
from pathlib import Path
import json, hashlib, subprocess, zipfile, re, datetime, importlib.util
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_HARDCLOSE_20261201_1655'
data=json.loads((D/'AUDIT_REPORT.json').read_text())
summary=data['summary'];mods=[m['name'] for m in data['modules']]
assert len(mods)==124 and summary['clean_print_axioms_declarations']==727
assert summary['no_sorryAx_in_accepted_receipts']
assert summary['published_GZK_unformalized']
assert not summary['unrestricted_global_weakBSD_proved']
assert not summary['E2605_unconditional_weakBSD_proved']
negative=(D/'GlobalWeakBSDLiteralFailure.log').read_text()
assert 'sorryAx' in negative, 'Negative control not detecting circular reasoning'
repo=Path('/root/arena/slots/fable-bsd/.oma/formal-conjectures')
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()==summary['pinned_git']
for n in mods:
    assert all((D/(n+s)).is_file() for s in ('.lean','.olean','.log'))
files=[D/(n+s) for n in mods for s in ('.lean','.olean','.log')]
# Entrypoint docs/complete cryptographic audit including negative control
entry=['HANDOFF.md','AUDIT_HARDCLOSE.py','AUDIT_HARDCLOSE.log','AUDIT_REPORT.json','REPLAY_HARDCLOSE.sh','REPLAY_CRITICAL.sh',
  'REPLAY_CRITICAL.full.log','SEAL_RELEASE.py','GlobalWeakBSDLiteralFailure.lean','GlobalWeakBSDLiteralFailure.log',
  'GEN_K5000_GRID_LEAN.py','GEN_K5000_TAIL_LEAN.py','GEN_K5000_TAIL_AGG.py','GEN_K5000_QNODES.py','GEN_K5000_HORNER.py',
  'GEN_K5000_VERIFIED_TABLE.py','GEN_K5000_COEFF_HIERARCHY.py','GEN_K5000_SIGNED_PANELS.py',
  'EXACT_BLOCK_K5000_TAIL.py','OPTIMIZE_K5000_BLOCK_MULTI.py','OPTIMIZE_K5000_GRID.py','EXPLORE_K5000.py']
for x in entry:
    p=D/x
    assert p.is_file(),f'MISSING {x}'
    files.append(p)
# retain all 128-node pure rational and original-grid candidate data; marked untrusted
raw=['K5000_BLOCK_448_CANDIDATE.json','K5000_BLOCK_OPTIMAL_128_CANDIDATE.json',
     'K5000TAILNODE_MANIFEST.json','K5000_QNODES_MANIFEST.json',
     'K5000_COEFF_TABLE_MANIFEST.json','K5000_448_CANDIDATE.json',
     'EXACT_BLOCK_K5000_TAIL.log','OPTIMIZE_K5000_BLOCK_MULTI.log','GEN_K5000_QNODES.log',
     'GEN_K5000_HORNER.log','GEN_K5000_VERIFIED_TABLE.log','GEN_K5000_COEFF_HIERARCHY.log']
for x in raw:
    p=D/x
    if p.is_file():files.append(p)
handoff=ROOT/'GPT6_HARDCLOSE_5000_FULL_NUMERIC_CLOSURE_HANDOFF_20261201.md'
assert handoff.is_file() and handoff.read_bytes()==(D/'HANDOFF.md').read_bytes()
files.append(handoff)
replay=(D/'REPLAY_CRITICAL.full.log').read_text()
assert 'SCRIPT_EXIT=0' in replay and 'CRITICAL_SEVEN_KERNEL_REPLAY_SUCCESSFUL' in replay
stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
info={'utc':stamp,'repo_git_sha':summary['pinned_git'],'lean_version':summary['lean_kernel_version'],
      'kernel_clean_modules':124,'clean_axiom_audits':727,
      'standard_axioms':['propext','Classical.choice','Quot.sound'],
      'first_5000_actual_elliptic_coefficients_eligible':998,
      'positive_signed_nonzero_coefficients':258,'negative_signed_nonzero_coefficients':269,
      'zero_coefficients':471,
      'actual_real_fourier_tail_node_certificates':128,'actual_real_q_endpoint_brackets':129,
      'actual_signed_horner_integer_comparisons':256,'actual_signed_log3_integral_panels':128,
      'true_actual_E2605_M3_strictly_positive_unconditional':True,
      'true_actual_E2605_central_order_one_or_three_unconditional':True,
      'true_actual_E2605_weakBSD_iff_H1_zero_unconditional':True,
      'true_actual_E2605_weakBSD_of_explicit_PublishedGZK_premise':True,
      'one_unproved_E2605_GZK_rank_one_theorem':True,
      'unconditional_E2605_weakBSD':False,'original_unrestricted_weak_BSD':False,
      'global_target_negative_control_exit0_but_sorryAx_AUDIT_REJECTS':True,
      'critical_replay_exit0':True,'LeftToSolve_points_earned_from_this':0,
      'instructions':'Original global target remains by sorry. Do not equate exact E2605 finite proof with unrestricted BSD or count error-recovery sorryAx as proof.'}
(D/'SEAL.json').write_text(json.dumps(info,indent=2)+'\n')
files.append(D/'SEAL.json')
files=sorted(set(files),key=lambda p:str(p.relative_to(ROOT)))
assert all(f.is_file() for f in files)
manifest=D/'SHA256SUMS'
manifest.write_text(''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT)}\n' for p in files))
archive=D/'SOURCE_RECEIPTS_BUNDLE.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6,allowZip64=True) as z:
    for p in files+[manifest]:z.write(p,str(p.relative_to(ROOT)))
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    assert len(z.namelist()) == len(files)+1
print(json.dumps(info,indent=2))
print('FILES_SEALED',len(files),'ZIP_BYTES',archive.stat().st_size,
      'ZIP_SHA256',hashlib.sha256(archive.read_bytes()).hexdigest())
print('SEAL_PASS_NOT_GLOBAL_BSD')
