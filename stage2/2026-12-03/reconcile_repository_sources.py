#!/usr/bin/env python3
"""Stage2 Pass5C exact byte identity vs the current 9,253 GitHub tracked blobs.

Compares actual SHA1(blob <size>\\0<bytes>) to repository Git object SHA,
never path similarity alone; checks missing, duplicate, divergent versions.
"""
import argparse,csv,collections,hashlib,json
from pathlib import Path

def read(path):
 with open(path,newline="") as f:yield from csv.DictReader(f,delimiter="\t")
def write(path,rows):
 if not rows:return
 with open(path,"w",newline="") as f:
  w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter="\t",lineterminator="\n")
  w.writeheader();w.writerows(rows)

def main():
 ap=argparse.ArgumentParser()
 ap.add_argument("--out",type=Path,required=True)
 ap.add_argument("--github-tree-dir",type=Path,required=True)
 a=ap.parse_args();d=a.out
 gh={}
 for part in sorted(a.github_tree_dir.glob("github_main_tree.part*.tsv")):
  for l in part.read_text().splitlines():
   path,size,g=l.split("\t")
   gh[path]={"size":int(size),"gitblob":g}
 ins=list(read(d/"SOURCE_OCCURRENCES_MASTER_LEDGER.tsv"))
 ext=list(read(d/"ARENA_SOLVE_ADDITIONAL_LEAN.tsv"))
 byhash=collections.defaultdict(list)
 for r in ins:
  if r["git_blob_sha1_rehashed"]:byhash[r["git_blob_sha1_rehashed"]].append((r["source_path"],r["source_sha256_stage1"],"Stage1"))
 for r in ext:byhash[r["github_blob_sha1"]].append((r["original_path"],r["source_sha256"],"ArenaExtension"))
 prefix="oracle/evidence/lts-arena-20261128/weakbsd/box-src"
 by_source_path={}
 for r in ins:by_source_path[r["source_path"]]=(r["git_blob_sha1_rehashed"],r["source_sha256_stage1"],"Stage1")
 for r in ext:by_source_path[r["original_path"]]=(r["github_blob_sha1"],r["source_sha256"],"ArenaExtension")
 version_divergences=[]
 mapped=[]
 for p,(g,sh,srctag) in by_source_path.items():
  expected=prefix+p
  if expected in gh:
   if gh[expected]["gitblob"]!=g:
    version_divergences.append(dict(
     original_source_path=p,source_family=srctag,
     original_source_sha256=sh,current_source_git_blob=g,
     github_archive_path=expected,github_archive_git_blob=gh[expected]["gitblob"],
     source_version_status="PATH_MATCH_BUT_DIFFERENT_BYTES__BOTH_VERSIONS_MUST_BE_PRESERVED",
     merge_policy="Do not overwrite earlier source; preserve separate time-indexed versions",
    ))
   else:
    mapped.append(p)
 github_lean=[(p,meta) for p,meta in gh.items() if p.endswith(".lean")]
 repo_unindexed=[];same=0
 for p,meta in sorted(github_lean):
  matching=byhash.get(meta["gitblob"],[])
  if matching:same+=1;continue
  prefix_type=(
   "positive-rank-20261130" if p.startswith("oracle/evidence/bsd-positive-rank") else
   "repository-weakbsd" if "/weakbsd/" in p else "other"
  )
  repo_unindexed.append(dict(
   repo_path=p,bytes=meta["size"],git_blob_sha1=meta["gitblob"],
   branch_snapshot="0420c99ca3e6a17d4c9e93852cb0c741e65968bf",
   archive_section=prefix_type,
   scope_status="IN_GITHUB_REPO_BUT_NO_IDENTICAL_STAGE1_OR_ARENA_EXTENSION_SOURCE",
   next_step="Read repository source; do not infer missing original work",
  ))
 summary={
  "github_main_head_prior_to_this_pass":"0420c99ca3e6a17d4c9e93852cb0c741e65968bf",
  "all_tracked_blobs_at_snapshot":len(gh),
  "tracked_lean_source_paths":len(github_lean),
  "tracked_lean_paths_exactly_present_as_a_freshly_rehashed_source_in_combined_local_index":same,
  "github_lean_paths_without_identical_stage1_or_arena_source":len(repo_unindexed),
  "github_lean_unmatched_distinct_git_blobs":len({r["git_blob_sha1"] for r in repo_unindexed}),
  "locally_indexed_source_paths_with_same_repo_mirror_path_but_different_bytes":len(version_divergences),
  "locally_indexed_original_source_path_count":len(by_source_path),
  "locally_indexed_distinct_sha256_count":len({r[1] for r in by_source_path.values()}),
  "meaning":"Main repo tree snapshot vs source-hashed stage1 and bounded /root/arena/solve extension; counts are not proof-status or authorship findings.",
 }
 write(d/"GITHUB_UNMATCHED_LEAN_PATHS.tsv",repo_unindexed)
 write(d/"SOURCE_VERSION_DIVERGENCES.tsv",version_divergences)
 (d/"REPO_RECONCILIATION.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
 print(json.dumps(summary,indent=2))
 print("DIVERGENT:");[print(" ",v["original_source_path"]) for v in version_divergences]

if __name__=="__main__":main()
