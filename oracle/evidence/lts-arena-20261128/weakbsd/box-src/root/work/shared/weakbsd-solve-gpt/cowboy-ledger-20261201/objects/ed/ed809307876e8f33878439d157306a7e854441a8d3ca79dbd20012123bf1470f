#!/usr/bin/env python3
"""Fail-closed SHA256 seal and reproducible-source bundle for BSD campaign III.
Never labels a failed whole-target proof as clean.
Requires BOTH independent integrated and deep compiler replays to pass
their expected clean/error contracts.
"""
from pathlib import Path
import hashlib,json,zipfile,re,datetime,subprocess
D=Path('/root/work/shared/weakbsd-solve-gpt/gpt6-campaign-3')
R=D.parent
S=Path('/root/arena/slots/fable-bsd/.oma/formal-conjectures')
summary=json.loads((D/'summary.json').read_text())
deep=json.loads((D/'deep_summary.json').read_text())
assert summary['source_checks']==18
assert summary['CLEAN_auxiliary']==12
assert summary['ERROR_whole_target']==6
assert not summary['unexpected']
assert summary['unrestricted_weakBSD_PROVED'] is False
assert deep['total']==8 and deep['clean']==8 and deep['errors']==0 and deep['succeeded']
own=['ZeroFree','ZeroFreeFour','ZeroFreeFive','ZeroFreeTenth',
'EllipticZeroFree','EllipticZeroFreeBest','EllipticTenth','ToyEulerCentral',
'ToyRightControl','EllipticLogarithm','EllipticLogDerivative',
'ExactRankBridge','EllipticInverseBound','EllipticOrderRight',
'InverseDivisorBound','InverseCoefficient','InverseSummability',
'EllipticInverseLog','InverseValueGeneric']
declarations=[]
paths=[]
for fn in own:
    source=D/(fn+'.lean')
    log=D/(fn+'.log')
    assert source.is_file() and log.is_file()
    code=source.read_text()
    contents=log.read_text()
    assert 'error:' not in contents and 'sorryAx' not in contents,(fn,contents)
    for name in re.findall(r'^theorem\s+([^\s(]+)',code,re.M):
        assert '#print axioms '+name in code and name in contents,(fn,name)
        declarations.append({'name':'GPT6Campaign3.'+name,'source':str(source)})
    paths.extend([source,log])
assert len(declarations)==31,len(declarations)
paths.extend([D/p for p in [
'FINAL_HANDOFF.md','TECHNICAL_29_PHASE_THIRD_RUN.md',
'generate_ledger.py','replay.py','replay_deep.py','seal.py',
'results.json','summary.json','deep_results.json','deep_summary.json',
'replay.stdout','replay_deep.stdout',
'whole_target_fresh.lean','WholeTargetAttack.lean',
'WholeAfterInverse.lean',
'whole_target_fresh.log','WholeTargetAttack.log',
'WholeAfterInverse.log'
]])
paths.extend([D/(f'{name}.log') for name in
['A01','A02','A03','A04','A05','A06','A07','A08','A09','A10','A11','A12',
 'F01','F02','F03','F04','F05','F06']])
paths.extend([D/(name+'.replay.log') for name in [
'ToyRightControl','EllipticInverseBound','EllipticOrderRight',
'InverseDivisorBound','InverseCoefficient','InverseSummability',
'EllipticInverseLog','InverseValueGeneric']])
paths.extend([R/'GPT6_CAMPAIGN3_RESEARCH_HANDOFF.md',
 R/'GPTDoctrineRounds/results.json',
 R/'GPT6_CAMPAIGN_20261130/TECHNICAL_29_PHASE_CYCLE.md'])
assert all(p.is_file() for p in paths),[str(p) for p in paths if not p.is_file()]
lines=[f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(R)}' for p in paths]
(D/'SHA256SUMS').write_text('\n'.join(lines)+'\n')
checks={'sealed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'lean':'4.33.1','formal_conjectures_commit':subprocess.check_output(
    ['git','rev-parse','HEAD'],cwd=S,text=True).strip(),
 'new_public_proofs':len(declarations),
 'source_files':len(own),
 'new_replay_clean':20,'whole_target_errors':6,
 'whole_target_open':True,
 'procedural_29_separate_user_gate':False,
 'original_sources_credit_preserved':True,
 'sha_file_count':len(paths),
 'proof_declarations':declarations}
(D/'SEAL.json').write_text(json.dumps(checks,indent=2))
bundle=D/'SOURCE_RECEIPTS_BUNDLE.zip'
with zipfile.ZipFile(bundle,'w',compression=zipfile.ZIP_DEFLATED,
    compresslevel=8) as z:
    for p in paths+[D/'SHA256SUMS',D/'SEAL.json']:
        z.write(p,p.relative_to(R))
print('SEALED',checks['new_public_proofs'],'new CLEAN theorems',
      'over',checks['source_files'],'own modules')
print('REPLAY 20 CLEAN 6 WHOLE-TARGET ERROR')
print('SHA256 FILES',len(paths))
print('ZIP',bundle,bundle.stat().st_size)
