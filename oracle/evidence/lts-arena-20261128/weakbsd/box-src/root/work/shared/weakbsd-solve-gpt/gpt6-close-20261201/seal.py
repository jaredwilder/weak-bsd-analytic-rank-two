#!/usr/bin/env python3
"""Fail-closed SHA256 seal, no unsupported mathematical success claim."""
from pathlib import Path
from hashlib import sha256
import zipfile,json,datetime,subprocess,re
root=Path("/root/work/shared/weakbsd-solve-gpt")
D=root/"gpt6-close-20261201"
names=["GZKRank3Bridge","GZKPairJet","E2605OneMomentClose",
"CornerEnvelope","CornerIntegralEnvelope","HeatScale","HeatOrderScale",
"BlockBridge","E2605ExplicitSelfDual","E2605RealHeat",
"E2605NormalizedRapid","E2605NormalizedOrder","E2605Moment3Close"]
log=(D/"REPLAY.full.log").read_text()
assert "REPLAY ALL 13 OWN LEAN MODULES CLEAN" in log
assert "SCRIPT_EXIT=0" in log
assert log.count("CLEAN ") >= 13
paths=[D/"REPLAY.sh",D/"REPLAY.full.log",D/"HANDOFF.md",
  D/"E2605Moment3ExactInterval.py", D/"moment3_survey.py",
  D/"E2605_M3_interval_H8.json",D/"E2605_M3_interval_H16.json",
  D/"replay_M3_H8.log",D/"replay_M3_H16.log",D/"seal.py",
  root/"GPT6_E2605_FE_CLOSE_HANDOFF_20261201.md"]
seen=[]
for name in names:
  source=D/(name+".lean")
  audit=D/("replay_"+name+".log")
  assert source.is_file() and audit.is_file()
  src=source.read_text()
  txt=audit.read_text()
  assert "sorryAx" not in txt and "error:" not in txt, (name,txt)
  checks=re.findall(r"#print axioms\s+(\S+)",src)
  assert len(checks)>0,name
  for x in checks:
    assert x in txt,name+" "+x
  seen.append((name,len(checks)))
  paths.extend([source,D/(name+".log"),audit])
  p=D/(name+".olean")
  assert p.is_file(),str(p)
  # .olean excluded from zip to keep it compact, but reproducible from sources.
for h in (8,16):
  x=json.loads((D/f"E2605_M3_interval_H{h}.json").read_text())
  assert x["positive_lower_bound"] is True
  assert x["double_precision_used"] is False
  assert x["LEAN_KERNEL_PROVED"] is False
assert all(p.is_file() for p in paths),[str(p) for p in paths if not p.is_file()]
lines=[sha256(p.read_bytes()).hexdigest()+"  "+str(p.relative_to(root)) for p in paths]
(D/"SHA256SUMS").write_text("\n".join(lines)+"\n")
summary={
 "date":datetime.datetime.now(datetime.timezone.utc).isoformat(),
 "lean_version":"4.33.1",
 "formal_conjectures_commit":subprocess.check_output(
    ["git","rev-parse","HEAD"],
    cwd="/root/arena/slots/fable-bsd/.oma/formal-conjectures",text=True).strip(),
 "own_clean_modules":len(names),
 "own_declarations_with_axiom_audit":sum(n for _,n in seen),
 "full_weakBSD_proved":False,
 "curve_E2605_weakBSD_Lean_unconditionally_proved":False,
 "GZK_low_rank_Lean_proved":False,
 "external_M3_interval_Lean_proved":False,
 "external_M3_H8_interval":[709994,1695493],
 "external_M3_H16_interval":[949067,1439386],
 "mathematically_conditional_E2605_close_theorem":True,
 "source_audits":seen,
 "sha256_file_count":len(paths),
}
(D/"SEAL.json").write_text(json.dumps(summary,indent=2))
bundle=D/"SOURCE_RECEIPTS_BUNDLE.zip"
with zipfile.ZipFile(bundle,"w",compression=zipfile.ZIP_DEFLATED,
    compresslevel=8) as z:
  for p in paths+[D/"SHA256SUMS",D/"SEAL.json"]:
    z.write(p,p.relative_to(root))
with zipfile.ZipFile(bundle) as z:
  assert z.testzip() is None
print("SEALED",summary)
print("ZIP",bundle,bundle.stat().st_size,"bytes, SHA256",sha256(bundle.read_bytes()).hexdigest())
