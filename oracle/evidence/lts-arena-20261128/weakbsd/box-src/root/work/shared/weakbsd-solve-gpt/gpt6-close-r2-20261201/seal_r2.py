#!/usr/bin/env python3
"""Fail-closed proof receipt seal of complete E2605 618-node real grid lane.
This does not assert unrestricted or unconditional E2605 BSD.
"""
from pathlib import Path
from hashlib import sha256
import json,re,zipfile,subprocess,datetime,collections
ROOT=Path("/root/work/shared/weakbsd-solve-gpt")
D=ROOT/"gpt6-close-r2-20261201"
levels=[
 ("LogReceipt",78,618,1),
 ("ExpReceipt",78,1236,2),
 ("RealNodePair",78,618,1)]
basenames=[
 "LogSharpTailFresh","LogSharpDyadic","LogCubeReceipts",
 "RationalLogCore","RationalExpCore","ExpAlternatingSharp",
 "RationalExpSharpCore","RationalExpSharpQBounds",
 "GridPartitionProof","GridRowsCorrespondence","GridOriginalIndex",
 "SignedOriginalPanelCore","E2605OriginalWitnessReduction"
]
replays=[
 ("REPLAY_LOG_NODES.full.log","KERNEL_CLEAN_LOG3_NODES 618 OF 618"),
 ("REPLAY_EXP_NODES.full.log","KERNEL_CLEAN_TRUE_EXP_BRACKETS 618/618"),
 ("REPLAY_REAL_GRID.full.log","KERNEL_CLEAN_ORIGINAL_REAL_GRID 618/618")]
paths=set()
counts={}
for prefix,nblocks,nclaims,claims_per_node in levels:
  total=0
  for i in range(nblocks):
    stem=f"{prefix}_{i:03}"
    src=D/(stem+".lean")
    log=D/(stem+".log")
    ole=D/(stem+".olean")
    assert all(p.is_file() for p in (src,log,ole)),stem
    t=src.read_text()
    out=log.read_text()
    assert "error:" not in out and "sorryAx" not in out,(stem,out[-200:])
    claim_count=t.count("#print axioms ")
    logged=out.count("depends on axioms:")
    assert claim_count==logged,(stem,claim_count,logged)
    assert out.count("depends on axioms: [propext, Classical.choice, Quot.sound]")==logged,(stem,out[-300:])
    total+=claim_count
    paths.update((src,log))
  assert total==nclaims,(prefix,total,nclaims)
  counts[prefix]=total
for stem in basenames:
  src=D/(stem+".lean")
  log=D/(stem+".log")
  ole=D/(stem+".olean")
  assert all(p.is_file() for p in (src,log,ole)),str(src)
  t=src.read_text()
  out=log.read_text()
  assert "error:" not in out and "sorryAx" not in out,stem
  expected=t.count("#print axioms ")
  logged=out.count("depends on axioms:")+out.count("does not depend on any axioms")
  assert expected==logged,(stem,expected,logged,out[-350:])
  paths.update((src,log))
for filename,marker in replays:
  p=D/filename
  assert p.is_file()
  t=p.read_text()
  assert "SCRIPT_EXIT=0" in t and marker in t,(filename,t[-300:])
  assert "FAILED " not in t and "sorryAx" not in t and "LEAN_COMPILE_FAILED" not in t
  paths.add(p)
for ext in ("py","sh","json"):
  for p in D.glob("*."+ext):
    if p.name not in ("SEAL.json",):
      paths.add(p)
for p in (D/"HANDOFF.md",):
  assert p.is_file()
  paths.add(p)
base_root_handoff=ROOT/"GPT6_REAL_618_NODE_REPLAY_HANDOFF_20261201.md"
if base_root_handoff.is_file():
  paths.add(base_root_handoff)
order=sorted(paths,key=lambda p:str(p.relative_to(ROOT)))
sha_lines=[sha256(p.read_bytes()).hexdigest()+"  "+str(p.relative_to(ROOT)) for p in order]
(D/"SHA256SUMS").write_text("\n".join(sha_lines)+"\n")
summary=dict(
  time_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
  lean_version="4.33.1",
  formal_conjectures_commit=subprocess.check_output(
    ["git","rev-parse","HEAD"],
    cwd="/root/arena/slots/fable-bsd/.oma/formal-conjectures",text=True).strip(),
  verified_modules=dict(log=78,exp=78,real_grid=78,other_core=len(basenames)),
  verified_declarations=dict(log_nodes=618,exp_exact_and_actual=1236,paired_real_grid=618,
     total_generated=2472),
  original_grid_nodes=618,original_grid_cells=617,
  log_replay_exit=0,exp_replay_exit=0,real_grid_replay_exit=0,
  local_lean_core_no_sorryAx=True,
  global_full_weakBSD_proved=False,
  E2605_unconditional_Lean_proved=False,
  GZK_rank_one_theorem_formalized=False,
  full_100000_coefficient_horner_certificate_Lean_proved=False,
  GZK_is_explicit_hypothesis=True,
  source_audit_file_count=len(order),
  credential_note="No sorryAx or nonstandard axioms in clean standalone theorem chains; does not establish original BSD.",
)
(D/"SEAL.json").write_text(json.dumps(summary,indent=2)+"\n")
pack=D/"SOURCE_RECEIPTS_BUNDLE.zip"
with zipfile.ZipFile(pack,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=7) as z:
  for p in order+[D/"SHA256SUMS",D/"SEAL.json"]:
    z.write(p,p.relative_to(ROOT))
with zipfile.ZipFile(pack) as z:
  assert z.testzip() is None
print("SEALED",json.dumps(summary,indent=2))
print("SHA256SUMS",D/"SHA256SUMS")
print("ZIP",pack,pack.stat().st_size,"bytes; sha256",sha256(pack.read_bytes()).hexdigest())
