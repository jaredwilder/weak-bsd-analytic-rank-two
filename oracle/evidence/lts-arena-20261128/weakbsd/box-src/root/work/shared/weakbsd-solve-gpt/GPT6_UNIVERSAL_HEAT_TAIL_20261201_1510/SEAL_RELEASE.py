#!/usr/bin/env python3
from pathlib import Path
import json,re,hashlib,zipfile,subprocess,datetime
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510'
mods=['UniversalHeatTail','ActualUniversalComplexHeat','UniversalHeatQuantitative','UniversalFrickeSign','E2605FastAllCoefficients','SingleCoordinateRoot','TwoRootSum','OneDimensionalCM','E2605FastOneDimAllCoefficients','FastSeparateSmall','FastSeparateLarge']
paths=[];total_audits=0
for name in mods:
  src=D/(name+'.lean');log=D/(name+'.replay.log'); ole=D/(name+'.olean')
  assert all(p.is_file() for p in (src,log,ole)),name
  s=src.read_text(); out=log.read_text()
  assert 'error:' not in out and 'sorryAx' not in out,(name,out[-1000:])
  total_audits+=s.count('#print axioms')
  paths.extend([src,log])
assert total_audits==26,total_audits
full=D/'FullTargetLiteralAttack.replay.log'
assert full.is_file()
failure=full.read_text()
assert 'could not close the goal' in failure and 'sorryAx' in failure
rlog=D/'REPLAY.full.log'
assert rlog.is_file()
r=rlog.read_text()
assert 'CLEAN_PROOF_MODULES 11/11' in r and 'EXPECTED_FULL_BSD_ATTACK_FAILURE' in r and 'AUDIT_PASS' in r and 'SCRIPT_EXIT=0' in r
paths += [full,rlog,D/'HANDOFF.md',D/'REPLAY.sh',D/'check_axioms.py',D/'SEAL_RELEASE.py',ROOT/'GPT6_UNIVERSAL_HEAT_AND_1D_COEFF_HANDOFF_20261201.md']
for x in ['FastSeparateSmall.log','FastSeparateLarge.log','ActualUniversalComplexHeat.log','UniversalFrickeSign.log','UniversalHeatTail.log','E2605FastOneDimAllCoefficients.log','OneDimensionalCM.log']:
  p=D/x
  if p.is_file():paths.append(p)
assert len(mods)==11
commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd='/root/arena/slots/fable-bsd/.oma/formal-conjectures',text=True).strip()
assert commit=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
info={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'git_commit':commit,'lean':'4.33.1','clean_modules':11,'standard_axiom_audits':total_audits,'source_olean_replay_pass':True,'literal_full_BSD_proved':False,'literal_full_BSD_expected_failure':True,'all_E_heat_far_out_positive':True,'all_E_complex_heat_far_out_nonzero':True,'true_E2605_all_coefficients_have_1D_formula':True,'actual_E2605_coeff_99997':342,'100000_term_coefficient_table_verified':False,'383_panel_signed_numeric_checks_verified':False,'published_GZK_formalized':False,'note':'Clean release does NOT solve BSD; imported peer definitions & theorems already have their own receipts.'}
(D/'SEAL.json').write_text(json.dumps(info,indent=2)+'\n')
paths.append(D/'SEAL.json')
paths=sorted(set(paths),key=lambda p:str(p.relative_to(ROOT)))
(D/'SHA256SUMS').write_text('\n'.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(ROOT)) for p in paths)+'\n')
zpath=D/'SOURCE_RECEIPTS_BUNDLE.zip'
with zipfile.ZipFile(zpath,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=7) as z:
  for p in paths+[D/'SHA256SUMS']:
    z.write(p,str(p.relative_to(ROOT)))
with zipfile.ZipFile(zpath) as z: assert z.testzip() is None
print('SEALED',json.dumps(info,indent=2),'BUNDLE_BYTES',zpath.stat().st_size,'BUNDLE_SHA256',hashlib.sha256(zpath.read_bytes()).hexdigest())
