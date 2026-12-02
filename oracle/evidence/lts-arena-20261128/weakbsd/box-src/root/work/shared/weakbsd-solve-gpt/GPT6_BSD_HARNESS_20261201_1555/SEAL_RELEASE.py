#!/usr/bin/env python3
from pathlib import Path
import json,re,hashlib,zipfile,subprocess,datetime
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_BSD_HARNESS_20261201_1555'
mods=['LinearCMCoeffBound','LinearCMFourierTail','E2605Tail71679','FastGrid71679','ShortGridIntegral71679','E2605FastSparseAllCutoffs','Short21BSD71679','VariablePanelCertificate','HybridGrid25K','VariableCellSound','HybridVariableCellsSound','Hybrid25KConditionalClose','OddOnlyCM','OddBench24989']
required=['HANDOFF.md','REPLAY.sh','REPLAY_ODD.sh','ENV.sh','check_axioms.py','SEAL_RELEASE.py','REPLAY.full.log','REPLAY_ODD.full.log','FullTargetLiteralAttack.lean','FullTargetLiteralAttack.replay.log']
paths=[D/f for f in required]
count=0
for name in mods:
  src=D/(name+'.lean');log=D/(name+'.replay.log');ole=D/(name+'.olean')
  assert all(p.is_file() for p in (src,log,ole)),name
  code=src.read_text(); out=log.read_text()
  assert 'error:' not in out and 'sorryAx' not in out,(name,out[-1000:])
  names=re.findall(r'^#print axioms\s+([^\s]+)',code,re.M)
  assert len(names)>0,name
  count+=len(names)
  paths.extend([src,log,ole])
assert len(mods)==14 and count==32,(len(mods),count)
assert 'CLEAN_PROOF_MODULES_12_OF_12' in (D/'REPLAY.full.log').read_text()
assert 'SCRIPT_EXIT=0' in (D/'REPLAY.full.log').read_text()
assert 'ODD_SPEEDUP_REPLAY_2_OF_2' in (D/'REPLAY_ODD.full.log').read_text()
assert 'SCRIPT_EXIT=0' in (D/'REPLAY_ODD.full.log').read_text()
fl=(D/'FullTargetLiteralAttack.replay.log').read_text()
assert 'error:' in fl and 'sorryAx' in fl and 'could not close the goal' in fl
assert 'type_of% @WeierstrassCurve.Affine.Rat.weakBSD' in (D/'FullTargetLiteralAttack.lean').read_text()
commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd='/root/arena/slots/fable-bsd/.oma/formal-conjectures',text=True).strip()
assert commit=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
discovery=['BUILD_SHORT_GRID.py','SHORT_GRID_CANDIDATE_71679.json','PROBE_HETERO_25K.py','HYBRID_25K_CANDIDATE.json','GEN_HYBRID25K.py','OPTIMIZE_EARLY_25K.py','OPTIMIZED_25K_CANDIDATE.json','OPTIMIZE_EARLY_25K.log','BUILD_SHORT_GRID.log','PROBE_HETERO_25K.log','GEN_HYBRID25K.py','GEN_ONEPASS_HIST.py','OnePassHist1000.lean']
for name in discovery:
  p=D/name
  if p.is_file():paths.append(p)
handoff=ROOT/'GPT6_BSD_25K_HARNESS_HANDOFF_20261201.md'
assert handoff.is_file()
paths.append(handoff)
info={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'git_commit':commit,'lean':'4.33.1','lean_kernel_clean_modules':14,'standard_axiom_audits':32,'all_replays_exit_zero':True,'new_actual_E2605_all_coefficient_bound':'|a_n| <= 6n for n>=1','actual_71679_fourier_tail_le':'1/10000 for all t>=1','25k_actual_fourier_tail_two_regimes':'peer Lean-clean, epsilon=10000 at t>=1 and 1/10000 after second original node','71679_21_original_cells_positive':True,'25k_72_original_cells_positive':True,'25k_72_variable_error_cells_kernel_valid':True,'actual_E2605_25k_72_panel_conditional_theorem_kernel_clean':True,'25k_21_panel_horner_receipts_peer_kernel_clean':True,'25k_actual_coefficient_table_fully_verified':False,'GZK_published_rank_one_formalized':False,'E2605_unconditional_weak_BSD_proved':False,'unrestricted_original_weak_BSD_proved':False,'unchanged_global_target_attempt_expected_failure':True,'negative_control':'naive whole-histogram 1000 kernel check exhausted >75 sec and 12GB and was stopped, NOT accepted','note':'Successful replay is only an auxiliary proof audit, not a Millennium BSD proof or LeftToSolve score.'}
(D/'SEAL.json').write_text(json.dumps(info,indent=2)+'\n')
paths.append(D/'SEAL.json')
paths=sorted(set(paths),key=lambda p:str(p.relative_to(ROOT)))
assert all(p.is_file() for p in paths)
(D/'SHA256SUMS').write_text('\n'.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(ROOT)) for p in paths)+'\n')
zp=D/'SOURCE_RECEIPTS_BUNDLE.zip'
with zipfile.ZipFile(zp,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=7) as z:
  for p in paths+[D/'SHA256SUMS']:
    z.write(p,str(p.relative_to(ROOT)))
with zipfile.ZipFile(zp) as z: assert z.testzip() is None
print('SEALED',json.dumps(info,indent=2),'RECEIPTS_FILES',len(paths),'ZIP_BYTES',zp.stat().st_size,'ZIP_SHA256',hashlib.sha256(zp.read_bytes()).hexdigest())
