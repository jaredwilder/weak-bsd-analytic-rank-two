#!/usr/bin/env python3
"""Stage2 Pass5B: the previously omitted /root/arena/solve BSD tree.

One bounded root, no parent scans, no symlink traversal, no dependency vendors.
Computes source SHA256+Git blob SHA1 and exact historical Lean log records.
Does NOT assert successful Lean build merely from log snippets.
"""
import argparse
import collections
import csv
import hashlib
import json
import os
import re
from pathlib import Path

SKIP={".git",".lake","node_modules","__pycache__","target","build","dist",".oma"}
CODE=re.compile(r"(?m)^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(theorem|lemma|def|abbrev|structure|class|axiom|instance|inductive|opaque)\s+([A-Za-z0-9_\u00A0-\uffff.]+)")
CHECK=re.compile(r"(?m)^#print axioms\s+(\S+)")
IMPORT=re.compile(r"(?m)^import\s+(.+)$")
AX=re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]",re.S)
STANDARDS={"propext","Classical.choice","Quot.sound"}

def sha(data):return hashlib.sha256(data).hexdigest()
def gitsha(data):return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def write_tsv(path,headers,rows):
 with open(path,"w",newline="") as f:
  w=csv.DictWriter(f,fieldnames=headers,delimiter="\t",lineterminator="\n")
  w.writeheader();w.writerows(rows)

def main():
 ap=argparse.ArgumentParser()
 ap.add_argument("--root",type=Path,default=Path("/root/arena/solve"))
 ap.add_argument("--stage1",type=Path,required=True)
 ap.add_argument("--github-tree-dir",type=Path,required=True)
 ap.add_argument("--out",type=Path,required=True)
 a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=True)
 repo=collections.defaultdict(list)
 repo_by_path={}
 for part in sorted(a.github_tree_dir.glob("github_main_tree.part*.tsv")):
  for line in part.read_text().splitlines():
   path,size,h=line.split("\t")
   repo[h].append(path)
   repo_by_path[path]=h
 original=set()
 original_sha=set()
 with open(a.stage1/"PASS1_FILES.tsv",newline="") as f:
  for r in csv.DictReader(f,delimiter="\t"):
   original.add(r["path"])
   if r["extension"]==".lean":original_sha.add(r["sha256"])
 files=[]
 for base,folders,names in os.walk(a.root,followlinks=False):
  folders[:]=sorted(f for f in folders if f not in SKIP and not (Path(base)/f).is_symlink())
  for name in sorted(names):
   p=Path(base)/name
   if p.is_symlink() or not p.is_file():continue
   files.append(p)
 file_rows=[];lean_rows=[];log_rows=[];classes=collections.Counter()
 for p in files:
  data=p.read_bytes()
  h=sha(data);gh=gitsha(data)
  mirrors=repo.get(gh,[])
  expected="oracle/evidence/lts-arena-20261128/weakbsd/box-src"+str(p)
  row=dict(
   original_path=str(p),source_sha256=h,github_blob_sha1=gh,
   github_mirror_exact=int(expected in mirrors),
   github_identical_blob_count=len(mirrors),
   github_paths="|".join(mirrors[:4]),
   size=len(data),extension=p.suffix,
   in_original_stage1=int(str(p) in original)
  )
  file_rows.append(row);classes[p.suffix]+=1
  if p.suffix==".lean":
   s=data.decode("utf8",errors="replace")
   dec=CODE.findall(s)
   ch=CHECK.findall(s)
   im=IMPORT.findall(s)
   row=dict(row,decls=len(dec),axiom_requests=len(ch),
      error_prone_lexical_terms=",".join(q for q in ["sorry","sorryAx","admit","axiom","native_decide"] if re.search(r"\b"+q+r"\b",s)),
      imports="|".join(im[:8]),
      selected_terminal_names="|".join(n for kind,n in dec if re.search("weak.?BSD|analytic.?rank|rank.?two|rank.?one|height|farey|final|rank_zero|hasseweil",n,re.I))[:800],
      selected_axiom_checks="|".join(ch[:30]))
   lean_rows.append(row)
  elif p.suffix in (".log",".out") and len(data)<3_000_000:
   s=data.decode("utf8",errors="replace")
   rx=AX.findall(s)
   for th,axioms in rx:
    parsed={t.strip() for t in axioms.split(",") if t.strip()}
    log_rows.append(dict(
      log_path=str(p),theorem=th,transitive_axioms=",".join(sorted(parsed)),
      standard_axioms_only=int(parsed<=STANDARDS),
      log_contains_sorryAx=int("sorryAx" in s),
      log_contains_error=int(bool(re.search(r"(?m)^.*error:",s))),
      associated_lean_source=str(p.with_suffix(".lean")) if p.with_suffix(".lean").exists() else "",
      source_sha256=sha(p.with_suffix(".lean").read_bytes()) if p.with_suffix(".lean").exists() else "",
      log_source_sha256=h))
 ext_dup=original & {str(p) for p in files}
 if ext_dup:raise AssertionError(f"Overlap expected zero, actual paths {list(ext_dup)[:4]}")
 summary=dict(
    missing_root=str(a.root),source_scope_note="bounded original BSD arena solve, excluded by Stage1",
    additional_files=len(file_rows),additional_lean=len(lean_rows),
    original_stage1_path_overlap=len(ext_dup),
    lean_source_shas_already_present_elsewhere=sum(x["source_sha256"] in original_sha for x in lean_rows),
    truly_additional_distinct_lean_shas=len({x["source_sha256"] for x in lean_rows if x["source_sha256"] not in original_sha}),
    github_identical_blob_lean_matches=sum(bool(x["github_identical_blob_count"]) for x in lean_rows),
    github_exact_path_lean_matches=sum(bool(x["github_mirror_exact"]) for x in lean_rows),
    lean_with_print_axiom_request=sum(bool(x["axiom_requests"]) for x in lean_rows),
    historic_named_axiom_records=len(log_rows),
    historic_clean_axiom_only_entries=sum(r["standard_axioms_only"] and not r["log_contains_sorryAx"] and not r["log_contains_error"] for r in log_rows),
    by_extension=dict(classes),
    lexical_source_errors_not_proof_failures="A sorry token anywhere in a file is not a trusted proof diagnosis.",
    action_boundary="Do not infer theorem novelty, general BSD closure or proof validity without rebuild."
 )
 write_tsv(a.out/"ARENA_SOLVE_ADDITIONAL_FILES.tsv",list(file_rows[0]),file_rows)
 write_tsv(a.out/"ARENA_SOLVE_ADDITIONAL_LEAN.tsv",list(lean_rows[0]),lean_rows)
 if log_rows:write_tsv(a.out/"ARENA_SOLVE_ADDITIONAL_REPLAY_ENTRIES.tsv",list(log_rows[0]),log_rows)
 (a.out/"ARENA_SOLVE_EXTENSION_SUMMARY.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
 print(json.dumps(summary,indent=2))
 print("TOP TEN LARGEST SOURCE FILES",[(x["original_path"].rsplit("/",1)[-1],x["size"],x["decls"]) for x in sorted(lean_rows,key=lambda r:-r["size"])[:10]])

if __name__=="__main__":main()
