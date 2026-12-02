#!/usr/bin/env python3
"""SOLVE III independent full-stack Lean replay, fail-closed.
Only exit_code == 0 AND no sorryAx is CLEAN; nothing else is a proof.
The 28 predecessor whole-target shots are replayed in four source batches.
"""
from pathlib import Path
import subprocess, hashlib, json, datetime, time
root = Path('/root/work/shared/weakbsd-solve-gpt')
out = root/'gpt6-campaign-3'
cwd = Path('/root/arena/slots/fable-bsd/.oma/formal-conjectures')
pre = f'{out}:{root}/fearless-campaign-build:{root}/fearless-replay-build:{root}'
checks = [
 ('A01','gpt6-campaign-3/ZeroFree.lean', True),
 ('A02','gpt6-campaign-3/ZeroFreeFour.lean', True),
 ('A03','gpt6-campaign-3/ZeroFreeFive.lean', True),
 ('A04','gpt6-campaign-3/ZeroFreeTenth.lean', True),
 ('A05','gpt6-campaign-3/EllipticZeroFree.lean', True),
 ('A06','gpt6-campaign-3/EllipticZeroFreeBest.lean', True),
 ('A07','gpt6-campaign-3/EllipticTenth.lean', True),
 ('A08','gpt6-campaign-3/ToyEulerCentral.lean', True),
 ('A09','gpt6-campaign-3/EllipticLogarithm.lean', True),
 ('A10','gpt6-campaign-3/EllipticLogDerivative.lean', True),
 ('A11','gpt6-campaign-3/ExactRankBridge.lean', True),
 ('A12','GPT6_CAMPAIGN_Controls.lean', True),
 ('F01','gpt6-campaign-3/whole_target_fresh.lean', False),
 ('F02','gpt6-campaign-3/WholeTargetAttack.lean', False),
 ('F03','GPTDoctrineRounds/Batch02.lean', False),
 ('F04','GPTDoctrineRounds/Batch09.lean', False),
 ('F05','GPTDoctrineRounds/Batch16.lean', False),
 ('F06','GPTDoctrineRounds/Batch23.lean', False),
]
report=[]
for name,source,expect in checks:
    p=root/source
    cmd=f'LEAN_PATH="{pre}:$LEAN_PATH" lean "{p}"'
    start=time.monotonic()
    try:
        r=subprocess.run(['lake','env','bash','-c',cmd], cwd=cwd,
                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,timeout=240)
        code=r.returncode
        stdout=r.stdout
    except subprocess.TimeoutExpired as e:
        code=124
        stdout='CHECK TIMEOUT 240s: '+str(e)
    (out/(name+'.log')).write_text(stdout)
    actual_clean=(code==0 and 'sorryAx' not in stdout and ': error:' not in stdout)
    rec={'id':name,'file':source,'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
         'seconds':round(time.monotonic()-start,2),'lean_exit':code,
         'expected_clean':expect,'clean':actual_clean,
         'sorryAx_seen':'sorryAx' in stdout,
         'errors':[line for line in stdout.splitlines() if ': error:' in line][:20],
         'axiom_lines':[line for line in stdout.splitlines() if 'depends on axioms:' in line][:20],
         'log':str(out/(name+'.log'))}
    report.append(rec)
    (out/'results.json').write_text(json.dumps(report,indent=2,ensure_ascii=False))
    print(name,source, 'LEAN_RESULT', 'CLEAN' if actual_clean else 'ERROR',
       'exit',code, 'axiom_sorryAx',rec['sorryAx_seen'],'seconds',rec['seconds'],flush=True)
summary={'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'pinned_repo_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=cwd,text=True).strip(),
 'lean_version':'4.33.1','target':'type_of% @WeierstrassCurve.Affine.Rat.weakBSD',
 'source_checks':len(report),'CLEAN_auxiliary':sum(r['clean'] and r['expected_clean'] for r in report),
 'ERROR_whole_target':sum(not r['clean'] and not r['expected_clean'] for r in report),
 'unexpected':[(r['id'],r['file']) for r in report if r['clean'] != r['expected_clean']],
 'unrestricted_weakBSD_PROVED':False,
 'note':'These check 18 source files, including the 28 predecessor exact-target shots grouped into four Lean batch files; not 29 distinct chat replies.'}
(out/'summary.json').write_text(json.dumps(summary,indent=2))
print('SUMMARY',json.dumps(summary),flush=True)
