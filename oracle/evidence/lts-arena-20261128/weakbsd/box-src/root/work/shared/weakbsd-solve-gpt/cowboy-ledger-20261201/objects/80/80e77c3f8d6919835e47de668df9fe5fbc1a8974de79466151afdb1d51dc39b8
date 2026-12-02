#!/usr/bin/env python3
"""Independent Lean 4.33.1 replay of NEW, deeper campaign-3 helper files.
No expected errors in this batch; a single sorryAx or nonzero exit fails.
"""
from pathlib import Path
import subprocess,json,time,hashlib,datetime,sys
D=Path('/root/work/shared/weakbsd-solve-gpt/gpt6-campaign-3')
R=D.parent
S=Path('/root/arena/slots/fable-bsd/.oma/formal-conjectures')
pre=f'{D}:{R}/campaign2:{R}/fearless-campaign-build:{R}/fearless-replay-build:{R}'
names=['ToyRightControl','EllipticInverseBound','EllipticOrderRight',
  'InverseDivisorBound','InverseCoefficient','InverseSummability',
  'EllipticInverseLog','InverseValueGeneric']
result=[]
for name in names:
    p=D/(name+'.lean')
    cmd=f'LEAN_PATH="{pre}:$LEAN_PATH" lean "{p}"'
    start=time.monotonic()
    try:
        v=subprocess.run(['lake','env','bash','-c',cmd], cwd=S,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)
        code,output=v.returncode,v.stdout
    except subprocess.TimeoutExpired as e:
        code,output=124,str(e)
    (D/(name+'.replay.log')).write_text(output)
    clean=code==0 and 'sorryAx' not in output and 'error:' not in output
    entry={'module':name,'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
      'lean_exit':code,'clean':clean,'seconds':round(time.monotonic()-start,2),
      'error_lines':[l for l in output.splitlines() if 'error:' in l],
      'axioms':[l for l in output.splitlines() if 'depends on axioms:' in l],
      'log':str(D/(name+'.replay.log'))}
    result.append(entry)
    (D/'deep_results.json').write_text(json.dumps(result,indent=2))
    print(name,'CLEAN' if clean else 'ERROR',code,entry['seconds'],flush=True)
(D/'deep_summary.json').write_text(json.dumps({
   'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
   'total':len(result),'clean':sum(v['clean'] for v in result),
   'errors':sum(not v['clean'] for v in result),
   'succeeded':all(v['clean'] for v in result)},indent=2))
print('RESULT',len(result),'CLEAN',sum(v['clean'] for v in result),flush=True)
sys.exit(0 if all(v['clean'] for v in result) else 1)
