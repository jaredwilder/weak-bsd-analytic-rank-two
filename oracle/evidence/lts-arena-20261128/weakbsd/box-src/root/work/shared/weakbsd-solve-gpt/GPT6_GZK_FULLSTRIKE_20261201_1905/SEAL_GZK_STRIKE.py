#!/usr/bin/env python3
"""Seal COMPLETE actually kernel-checked E2605 Heegner arithmetic
and genuine complete signed-integer 80755 Tunnell count.
36 modules, 230 transitive axiom audits, no sorryAx, no fake BSD.
"""
from pathlib import Path
import json,hashlib,datetime,zipfile,subprocess,re
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_GZK_FULLSTRIKE_20261201_1905'
report=json.loads((D/'AUDIT_REPORT.json').read_text())
summary=report['summary']
assert summary['compiled_clean_modules']==36
assert summary['kernel_axiom_audits']==230
assert summary['zero_sorryAx_in_accepted_receipts']
assert not summary['E2605_H1_zero_proved']
assert not summary['unrestricted_weak_BSD_proved']
assert summary['signed_A_minus_2B']==-64
assert summary['semantic_count_all_integer_solutions_bijection_proved']
mods=[m['module'] for m in report['modules']]
assert len(mods)==len(set(mods))==36
files=[]
for n in mods:
 for suff in ('.lean','.olean','.log'):
    p=D/(n+suff)
    assert p.is_file(),('MISSING',n,suff)
    files.append(p)
other=[
 'HANDOFF.md','AUDIT_GZK_STRIKE.py','AUDIT_GZK_STRIKE.log','AUDIT_REPORT.json',
 'REPLAY_GZK_CRITICAL.sh','REPLAY_GZK_CRITICAL.full.log',
 'SEAL_GZK_STRIKE.py','HEEGNER_STRIKE.py','HEEGNER_STRIKE.log',
 'HEEGNER_31_CANDIDATE.json','gzk_setup.gp','twist_rank.gp','twist_rank.log',
 'twist_descent.gp','twist_descent.log','heegner_trace_probe.gp',
 'heegner_trace_probe.log','TUNNELL80755.py','TUNNELL80755.log',
 'TUNNELL_80755_CANDIDATE.json','GEN_TUNNELL80755_LEAN.py',
 'GEN_TUNNELL80755_LEAN.log','TUNNELL_REPLAY_MANIFEST.json',
 'HEIGHT_GAP_RECON.gp','HEIGHT_GAP_RECON.log',
]
for n in other:
 p=D/n
 assert p.is_file(),('MISSING_EVIDENCE',n)
 files.append(p)
# Peer formal context: 3 concrete dependencies from independently verified
# workspaces, collected so that zip is usable as cross-agent source handoff.
P=ROOT/'GPT6_HEEGNER_SPLITTING_20261201_1914'
for n in ['Heegner31LocalSplitting','Norm31LocalArithmetic',
          'Heegner31ProperEquivalence']:
 for suff in ('.lean','.olean','.log'):
  p=P/(n+suff)
  assert p.is_file(),('MISSING_PEER',n,suff)
  files.append(p)
root_handoff=ROOT/'GPT6_GZK_FULLSTRIKE_HEEGNER_TUNNELL_HANDOFF_20261201.md'
assert root_handoff.read_bytes()==(D/'HANDOFF.md').read_bytes()
files.append(root_handoff)
replay=(D/'REPLAY_GZK_CRITICAL.full.log').read_text()
assert 'SCRIPT_EXIT=0' in replay and 'CRITICAL_SIXTEEN_MODULE_REPLAY_SUCCESSFUL' in replay
pin=summary['pinned_git']
repo=Path('/root/arena/slots/fable-bsd/.oma/formal-conjectures')
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()==pin
seal={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'lean':'4.33.1','pinned_git':pin,'clean_modules':36,'named_axiom_audits':230,
 'standard_axioms':['propext','Classical.choice','Quot.sound'],
 'clean_replay_exit0':True,'zero_sorryAx':True,
 'Heegner_D':-31,'actual_E2605_conductor':217152800,
 'CM_order_N_ring_CRT_kernel_proved':True,
 'three_conductor_forms_and_sl2_classes_proved':True,
 'oriented_levelN_ideal_product_N_proved':True,
 'CM_ideal_class_order3_proved':True,
 'Tunnell_n':80755,'Tunnell_A_integer_solutions':576,
 'Tunnell_B_integer_solutions':320,'Tunnell_A_minus_2B':-64,
 'all_152_rows_kernel_checked':True,
 'full_integer_solution_cardinality_semantics_verified':True,
 'published_Tunnell_Waldspurger_formalized':False,
 'published_Gross_Zagier_formalized':False,
 'global_modular_parametrization_and_Heegner_trace_formalized':False,
 'published_Kolyvagin_Euler_system_formalized':False,
 'H1_E2605_exact_zero_proved':False,
 'E2605_unconditional_WeakBSD_proved':False,
 'unrestricted_weakBSD_proved':False,'accepted_submission_or_points':False,
 'root_handoff':str(root_handoff),
 'note':'Full BSD remains mathematically OPEN. Do not equate exact Tunnell counts or local CM Heegner algebra with proof of Gross-Zagier/Kolyvagin, Lprime=0, or global BSD.'}
(D/'SEAL.json').write_text(json.dumps(seal,indent=2)+'\n')
files.append(D/'SEAL.json')
files=sorted(set(files),key=lambda p:str(p.relative_to(ROOT)))
manifest=D/'SHA256SUMS'
manifest.write_text(''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT)}\n' for p in files))
archive=D/'SOURCE_RECEIPTS_BUNDLE.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6,allowZip64=True) as z:
 for p in files+[manifest]:
  z.write(p,str(p.relative_to(ROOT)))
with zipfile.ZipFile(archive) as z:
 assert z.testzip() is None
 assert len(z.namelist())==len(files)+1
print(json.dumps(seal,indent=2))
print('FILES_SEALED',len(files),'ZIP_BYTES',archive.stat().st_size,
      'ZIP_SHA256',hashlib.sha256(archive.read_bytes()).hexdigest())
print('SEAL_PASS_NOT_FULL_BSD')
