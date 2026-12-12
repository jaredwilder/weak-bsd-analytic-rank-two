#!/usr/bin/env python3
"""One-command frozen-snapshot reproducibility test for Stage2 Pass5.

Run:
 python3 stage2/2026-12-03/replay_pass5.py \
   --stage1 /path/to/INDEX_STAGE1 \
   --arena /root/arena/solve \
   --out /tmp/estate-pass5-replay

Requires the original mounted source tree, Stage1 index, Python stdlib.
Reads but never modifies original source. Checks each re-generated file against
the repository's SHA256 manifest, including stable gzip encodings.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

def h(data):return hashlib.sha256(data).hexdigest()

def main():
 ap=argparse.ArgumentParser()
 ap.add_argument("--stage1",type=Path,required=True)
 ap.add_argument("--arena",type=Path,default=Path("/root/arena/solve"))
 ap.add_argument("--out",type=Path,required=True)
 a=ap.parse_args()
 here=Path(__file__).resolve().parent
 a.out.mkdir(parents=True,exist_ok=True)
 tree=a.out/"github_tree_snapshot"
 tree.mkdir(exist_ok=True)
 (tree/"github_main_tree.part00.tsv").write_bytes(
   gzip.decompress((here/"GITHUB_MAIN_TREE.tsv.gz").read_bytes()))
 repo_snap=json.loads((here/"GITHUB_SNAPSHOT.json").read_text())
 assert len((tree/"github_main_tree.part00.tsv").read_bytes().splitlines())==repo_snap["tree_blob_entries"]
 assert h((tree/"github_main_tree.part00.tsv").read_bytes())==repo_snap["tree_raw_sha256"]
 print("Verified pinned main GitHub tree:",repo_snap["pinned_main_commit"],repo_snap["tree_blob_entries"],"blobs",flush=True)
 for src in ["estate_master_ledger.py","scan_arena_solve_extension.py","reconcile_repository_sources.py"]:
  cmd=[sys.executable,str(here/src),"--out",str(a.out),"--github-tree-dir",str(tree)]
  if src!="reconcile_repository_sources.py":
   cmd+=["--stage1",str(a.stage1)]
  if src=="scan_arena_solve_extension.py":cmd+=["--root",str(a.arena)]
  if src=="estate_master_ledger.py":cmd+=["--verify-live-bytes"]
  subprocess.run(cmd,check=True)
 manifest=json.loads((here/"MASTER_LEDGER_MANIFEST.json").read_text())["files"]
 required=["CAMPAIGN_MASTER_LEDGER.tsv","SOURCE_OCCURRENCES_MASTER_LEDGER.tsv",
 "RECEIPT_HIGH_SIGNAL_LEDGER.tsv","ARENA_SOLVE_ADDITIONAL_FILES.tsv",
 "ARENA_SOLVE_ADDITIONAL_LEAN.tsv","ARENA_SOLVE_ADDITIONAL_REPLAY_ENTRIES.tsv",
 "GITHUB_UNMATCHED_LEAN_PATHS.tsv","SOURCE_VERSION_DIVERGENCES.tsv",
 "ESTATE_COVERAGE.json","ARENA_SOLVE_EXTENSION_SUMMARY.json","REPO_RECONCILIATION.json",
 "CROSS_CAMPAIGN_EXACT_HASHES.tsv","HIGH_SCORE_SOURCE_CANDIDATES.tsv","SCOPE_ORIGIN_BOUNDARIES.json"]
 for name in required:
  file=a.out/name
  x=file.read_bytes()
  assert h(x)==manifest[name]["sha256"],f"{name}: regenerated raw SHA256 differs"
  zipped_name=name+".gz"
  if zipped_name in manifest:
   z=gzip.compress(x,compresslevel=9,mtime=0)
   assert h(z)==manifest[zipped_name]["sha256"],f"{zipped_name}: regenerated gzip differs"
 print(f"PASS: {len(required)} generated raw outputs and their known gzip variants match archived SHA256.")
 print("No files in original research tree were written.")
if __name__=="__main__":main()
