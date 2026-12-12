#!/usr/bin/env python3
"""Stage2 Pass5: deterministic research-estate inventory; read-only evidence processing.

INPUTS (immutable Stage1, not substituted with summaries):
  PASS1_FILES.tsv, PASS1_CAMPAIGNS.tsv, PASS1_DECLARATIONS.jsonl,
  HISTORICAL_AXIOM_PRINTS.tsv, PASS1_DUPLICATE_SOURCES.jsonl
  github_main_tree.part*.tsv (live main snapshot captured via GitHub connector)

OUTPUTS: explicit scope-aware, deduplicated and source/receipt-linked ledgers.
All observations are mechanical. Scientific originality is NEVER auto-certified.
"""
import argparse
import collections
import csv
import hashlib
import json
import os
import re
from pathlib import Path

CATEGORY_PATTERNS = [
    ("weak_bsd",r"weak[_-]?bsd|weierstrasscurve.*bsd|birch.?swinnerton"),
    ("analytic_lfunctions",r"analytic[_-]?rank|hasse.?weil|mellin|lseries|lfunction|theta|fricke|euler.?factor|central.?zero"),
    ("farey_modular_symbols",r"farey|manin|modular.?symbol|modularsymbol|gamma0|cusp|tunnell|mod32"),
    ("heights_nt",r"neron.?tate|canonical.?height|heegner.?height|height.?pairing|northcott|regulator|parallelogram"),
    ("gross_zagier_heegner",r"gross.?zagier|gzk|heegner|artin.?base.?change|derivative.?formula"),
    ("kolyvagin_kummer_selmer",r"kolyvagin|kummer|selmer|frobenius|chebotarev|euler.?system"),
    ("cm_classgroup",r"cm71|cm31|class.?group|ideal.?class|quadratic.?field|gauss.?sum|complex.?multiplication"),
    ("descent_rank",r"rank.?two|rank.?three|rank.?one|rank.?zero|mordell.?weil|descent|rankfam|rank0fam|twist.?group"),
    ("finite_certificates",r"certificate|witness|coeff.?shard|exact.?matrix|binned|binblock|checker|certk\d"),
]
PATS=[(k,re.compile(p,re.I)) for k,p in CATEGORY_PATTERNS]
CORE_SCOPE_PREFIXES=("shared/","claude/","arena/race2","work/")
# Other LTS arena agent slots are tracked but not assumed to be BSD research.
BSD_PATTERN=re.compile(
 r"weak.?bsd|hass[e]?weil|e2605|e34|e41|e137|gross.?zagier|heegner|kolyvagin|"
 r"manin|farey|neron|bsd|gzk|selmer|tunnell|mod32|analytic_rank|"
 r"frob|kummer|cm71|cm31",re.I)
ENDPOINT=re.compile(
 r"weak.?bsd|analytic|rank|neron|height|farey|manin|modular|"
 r"gross|zagier|kolyvagin|heegner|cm71|cm31|kummer|frobenius|selmer|"
 r"e2605|e41|e137|e34|equivalence|regulator|lseries|mellin|euler",re.I)
SCORE_PATTERNS=[
 (re.compile(r"weak.?bsd",re.I),16),
 (re.compile(r"(e41|e137|e34|e2605|rank.{0,8}(two|three))",re.I),8),
 (re.compile(r"actual|true_|final|complete|normalized",re.I),3),
 (re.compile(r"height|neron|farey|heegner|frobenius|analytic|kummer|gross.?zagier|selmer",re.I),5),
]

def sha256(data):return hashlib.sha256(data).hexdigest()
def load_tsv(path):
    with open(path,newline="") as f: yield from csv.DictReader(f,delimiter="\t")
def write_tsv(path,headers,rows):
    with open(path,"w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=headers,delimiter="\t",extrasaction="ignore",lineterminator="\n")
        w.writeheader();w.writerows(rows)

def semantic_path(path):
    # Strip generic research-root name: "weakbsd-solve-gpt" is NOT a source-level theorem claim.
    if "/root/work/shared/weakbsd-solve-gpt/" in path:
        return path.split("/root/work/shared/weakbsd-solve-gpt/",1)[1]
    if path.startswith("/root/claude-solve/"):
        return path[len("/root/claude-solve/"):]
    if path.startswith("/root/arena/slots/"):
        return path.split("/root/arena/slots/",1)[1]
    return path

def classify(path, decls=(), checks=(), imports=()):
    # Title/filename and public declaration names, not arbitrary 1MB source body.
    names=" ".join(decls[:200])+" "+" ".join(checks[:100])
    context=semantic_path(path)+" "+names
    tags=[k for k,p in PATS if p.search(context)]
    # Classification from words is a DISCOVERY HINT, never proof relevance or novelty.
    return tags

def origin(scope):
    if scope.startswith("shared/"):return "gpt_shared"
    if scope.startswith("claude/"):return "claude_solve"
    if scope=="arena/race2":return "arena_race"
    if scope.startswith("arena/"):return "arena_other_LTS"
    if scope.startswith("work/"):return "work_campaign"
    return "other"

def scope_boundary(path,scope,terms):
    if origin(scope) in ("gpt_shared","claude_solve","arena_race","work_campaign"):
        if BSD_PATTERN.search(semantic_path(path)+" "+terms):return "BSD_CORE_CANDIDATE"
        return "BSD_REPOSITORY_ADJACENT_OR_UNCLASSIFIED"
    if BSD_PATTERN.search(semantic_path(path)+" "+terms):return "POSSIBLE_BSD_OVERLAP_IN_OTHER_LTS"
    return "OTHER_LTS_OR_UNCLASSIFIED"

def gh_mirrors(path):
    # For copied original box sources; other archive presentations are checked by blob identity.
    if path.startswith("/root/"):
        return "oracle/evidence/lts-arena-20261128/weakbsd/box-src"+path
    return ""

def githash(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\x00"+data).hexdigest()

def main():
    a=argparse.ArgumentParser()
    a.add_argument("--stage1",type=Path,required=True)
    a.add_argument("--github-tree-dir",type=Path,required=True)
    a.add_argument("--out",type=Path,required=True)
    a.add_argument("--verify-live-bytes",action="store_true",help="Reopen and SHA-256 every indexed Lean file; otherwise use Stage1 pinned identities only.")
    opt=a.parse_args();opt.out.mkdir(parents=True,exist_ok=True)
    stage=opt.stage1

    tree={}
    for part in sorted(opt.github_tree_dir.glob("github_main_tree.part*.tsv")):
        for line in part.read_text().splitlines():
            p,size,h=line.split("\t")
            if p in tree:raise AssertionError(f"duplicate GitHub path {p}")
            tree[p]=(int(size),h)
    if not tree:raise AssertionError("current repo tree missing")
    blobpaths=collections.defaultdict(list)
    for p,(size,h) in tree.items():blobpaths[h].append(p)

    raw=list(load_tsv(stage/"PASS1_FILES.tsv"))
    file_by_path={r["path"]:r for r in raw}
    if len(raw)!=len(file_by_path):raise AssertionError("duplicated file path in original index")
    totals=collections.Counter()
    for r in raw:totals[r["scope"]]+=1

    declarations={}
    by_sha=collections.defaultdict(list)
    scope_stats=collections.defaultdict(lambda: collections.Counter())
    areas=collections.defaultdict(lambda:collections.Counter())
    notable=[]
    for r in raw:
        k=r["scope"];s=scope_stats[k];s["files"]+=1;s["bytes"]+=int(r["size"])
        if r["extension"]==".lean":
            s["lean_source_occurrences"]+=1
            by_sha[r["sha256"]].append(r["path"])
        if r["kind"]=="source":s["source_files"]+=1
    for line in (stage/"PASS1_DECLARATIONS.jsonl").open():
        d=json.loads(line); path=d["path"]
        if path in declarations:raise AssertionError(f"Duplicate declaration path: {path}")
        declarations[path]=d
    lean_paths=[r["path"] for r in raw if r["extension"]==".lean"]
    if set(declarations)!=set(lean_paths):raise AssertionError(f"Pass1 paths vs decl: {len(declarations)} {len(lean_paths)}")
    if len(raw)!=39846:raise AssertionError(f"Unexpected Stage1 original file count {len(raw)}")
    if len(lean_paths)!=11862:raise AssertionError(f"Unexpected Stage1 Lean count {len(lean_paths)}")

    src_rows=[]; github_file_matches=0; git_blob_unique=set(); bytes_changed=[]; bsd_leans=0
    for i,path in enumerate(sorted(lean_paths)):
        f=file_by_path[path];d=declarations[path];scope=f["scope"]; ext=f["extension"]
        terms=" ".join(d.get("axiom_checks",[]))+" "+" ".join(d.get("declarations",[])[:120])
        boundary=scope_boundary(path,scope,terms)
        tags=classify(path,d["declarations"],d["axiom_checks"],d["imports"])
        if boundary=="BSD_CORE_CANDIDATE":bsd_leans+=1
        score=sum(w for pattern,w in SCORE_PATTERNS if pattern.search(semantic_path(path)+" "+terms))
        repo_ref=gh_mirrors(path)
        exact_path=repo_ref in tree
        git_paths=[]
        actual_git_blob_sha1=""
        byte_status="stage1-indexed-unchecked-now"
        # First use git source SHA1 only if the user requested expensive fresh byte inspection.
        if opt.verify_live_bytes:
            try:
                contents=Path(path).read_bytes()
                if sha256(contents)!=f["sha256"]:
                    bytes_changed.append(path);byte_status="source-drift-index-pin-disagrees"
                else:
                    byte_status="source-sha256-agrees-with-stage1"
                    gh=githash(contents)
                    actual_git_blob_sha1=gh
                    git_paths=blobpaths.get(gh,[])
                    if git_paths:
                        github_file_matches+=1
                        git_blob_unique.add(gh)
            except (OSError,ValueError):
                byte_status="original-file-inaccessible"
        # Can't imply a source is absent from GitHub when not matched by sha1 without hash check.
        row={
          "source_id":"SRC-"+hashlib.sha256(path.encode()).hexdigest()[:14],
          "origin":origin(scope),"campaign":scope,"source_path":path,
          "source_sha256_stage1":f["sha256"],"git_blob_sha1_rehashed":actual_git_blob_sha1,"size_bytes":f["size"],"source_boundary":boundary,
          "domain_hints":",".join(tags),"decl_count":d["declaration_total"],
          "axiom_print_requests":len(d["axiom_checks"]),
          "lexical_diagnostics":",".join(d.get("diagnostic_flag_terms",[])),
          "research_score_hint":score,
          "attempt_class_hint":("NEGATIVE_OR_FAILED_ATTEMPT" if re.search(r"/(negative|failed|failures|rejected)/",path,re.I) else ("EXPERIMENTAL_PROBE" if re.search(r"/(experimental|scratch|probe)/",path,re.I) else "UNASSESSSED_SOURCE")),
          "expected_github_mirror_path":repo_ref if exact_path else "",
          "github_blob_match_count":len(git_paths),
          "any_github_blob_identical_path":"|".join(git_paths[:3]) if git_paths else "",
          "other_identical_github_blob_paths_count":max(0,len(git_paths)-3),
          "verification":byte_status,
        }
        src_rows.append(row)
        s=scope_stats[scope];s["declaration_occurrences"]+=int(d["declaration_total"])
        s["axiom_requests"]+=len(d["axiom_checks"])
        s["hint_core"]+=int(boundary=="BSD_CORE_CANDIDATE")
        s["hint_overlap"]+=int(boundary=="POSSIBLE_BSD_OVERLAP_IN_OTHER_LTS")
        s["drift_count"]+=int(byte_status=="source-drift-index-pin-disagrees")
        s["sha256_verified"]+=int(byte_status=="source-sha256-agrees-with-stage1")
        s["github_content_matches"]+=int(bool(git_paths))
        for tag in tags:areas[scope][tag]+=1
        if score>=11 and (boundary in ("BSD_CORE_CANDIDATE","POSSIBLE_BSD_OVERLAP_IN_OTHER_LTS")):
            notable.append(row)

    # Read historical axiom prints in entirety (14,633 rows), never conflate filename
    # or global theorem name with a particular final proof's complete dependency tree.
    receipts=list(load_tsv(stage/"HISTORICAL_AXIOM_PRINTS.tsv"))
    outcome=collections.Counter()
    important_receipts=[]
    receipts_by_campaign=collections.defaultdict(lambda:collections.Counter())
    for i,r in enumerate(receipts):
        log=r["log_path"]; th=r["theorem"]
        stem=log.removesuffix(".replay.log").removesuffix(".lean.out").removesuffix(".out").removesuffix(".log")
        suspected_src=stem+".lean"
        row_file=file_by_path.get(suspected_src)
        # Receipt path may reflect a different build log location; pairing is heuristic.
        scope=row_file["scope"] if row_file else next((file_by_path[p]["scope"] for p in (log,) if p in file_by_path),"UNLINKED")
        r["heuristic_source_path"]=suspected_src if row_file else ""
        r["heuristic_source_sha256"]=row_file["sha256"] if row_file else ""
        r["log_scope"]=scope
        st=r["standard_axioms_only"]=="True"; sorry=r["log_has_sorryAx"]=="True"; err=r["log_has_error"]=="True"
        s=("standard_named_axioms" if st else "nonstandard_or_unparsed") + ("_log_sorryAx" if sorry else "") + ("_log_error" if err else "")
        r["recorded_status"]=s
        outcome[s]+=1
        receipts_by_campaign[scope]["receipt_count"]+=1
        receipts_by_campaign[scope]["clean_log_entry"]+=int(st and not sorry and not err)
        receipts_by_campaign[scope]["nonclean_log_entry"]+=int(not(st and not sorry and not err))
        if ENDPOINT.search(th):
            important_receipts.append(r)

    # Identity graph across copied-source SHA256; does NOT assert copy direction or authorship.
    cross=[]
    for h,paths in sorted(by_sha.items()):
        if not h or len(paths)<2:continue
        origin_keys=sorted({origin(file_by_path[x]["scope"]) for x in paths})
        campaigns=sorted({file_by_path[x]["scope"] for x in paths})
        if len(origin_keys)>1 or len(campaigns)>1:
            cross.append(dict(
                sha256=h,occurrences=len(paths),origin_kinds=",".join(origin_keys),
                campaign_count=len(campaigns),campaigns="|".join(campaigns[:9]),
                path_examples="|".join(paths[:5]),
                **{"cross_agent":int(len(origin_keys)>1)}
            ))

    campaigns=[]
    for k in sorted(scope_stats):
        s=scope_stats[k];tags=areas[k]
        domain_str=",".join(f"{p}:{n}" for p,n in tags.most_common(5))
        known=receipts_by_campaign.get(k,collections.Counter())
        campaigns.append(dict(
            campaign_id="CMP-"+hashlib.sha256(k.encode()).hexdigest()[:12],
            campaign=k,origin=origin(k),files=s["files"],lean_occurrences=s["lean_source_occurrences"],
            index_declaration_occurrences=s["declaration_occurrences"],
            axiom_print_requests=s["axiom_requests"],file_bytes=s["bytes"],
            bsd_core_name_hints=s["hint_core"],other_lts_bsd_name_hints=s["hint_overlap"],
            domain_hints=domain_str,clean_historical_axiom_log_entries=known["clean_log_entry"],
            nonclean_historical_axiom_log_entries=known["nonclean_log_entry"],
            verified_indexed_source_shas=s["sha256_verified"],
            matched_identical_github_blobs=s["github_content_matches"],
            scientific_novelty_status="UNASSESSED_BY_AUTOMATED_INDEX",
            proof_trust_status="PER_THEOREM_REPLAY_REQUIRED"
        ))
    if len(campaigns)!=914:raise AssertionError(f"Expected 914 indexed campaigns, got {len(campaigns)}")

    # Curated prior Pass4 claims: automatic report identifies matched archive source only.
    summary={
        "study_scope":"frozen Stage 1 original indexed paths + live GitHub main snapshot",
        "github_main_blob_count":len(tree),
        "stage1_original_file_occurrences":len(raw),
        "stage1_lean_source_occurrences":len(src_rows),
        "unique_lean_sha256":len({r["source_sha256_stage1"] for r in src_rows if r["source_sha256_stage1"]}),
        "campaigns_total":len(campaigns),
        "bsd_core_lexical_candidates_in_primary_workspaces":bsd_leans,
        "historic_theorem_axiom_log_rows_including_repeats":len(receipts),
        "hist_axiom_receipt_outcomes":dict(outcome),
        "high_signal_endpoint_receipts":len(important_receipts),
        "cross_campaign_lean_source_sha_groups":len(cross),
        "cross_agent_source_sha_groups":sum(r["cross_agent"] for r in cross),
        "fresh_sha256_checked_lean_sources":sum(s["sha256_verified"] for s in scope_stats.values()),
        "fresh_index_source_drift_count":len(bytes_changed),
        "same_blob_found_in_git_for_lean_occurrences":github_file_matches,
        "github_distinct_content_blobs_matched":len(git_blob_unique),
        "scope_caveat":"Arena agent slots include unrelated LeftToSolve; any scope classification is heuristic, not theorem-by-theorem assessment.",
        "inference_caveat":"Index has no proof-dag resolution, source dedup only SHA identity, and log pairing is heuristic. No automatic novelty or Lean validation.",
    }
    write_tsv(opt.out/"CAMPAIGN_MASTER_LEDGER.tsv",list(campaigns[0]),campaigns)
    write_tsv(opt.out/"SOURCE_OCCURRENCES_MASTER_LEDGER.tsv",list(src_rows[0]),src_rows)
    write_tsv(opt.out/"RECEIPT_HIGH_SIGNAL_LEDGER.tsv",list(important_receipts[0]),important_receipts)
    write_tsv(opt.out/"CROSS_CAMPAIGN_EXACT_HASHES.tsv",list(cross[0]),cross)
    write_tsv(opt.out/"HIGH_SCORE_SOURCE_CANDIDATES.tsv",list(notable[0]),notable)
    (opt.out/"ESTATE_COVERAGE.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
    (opt.out/"SCOPE_ORIGIN_BOUNDARIES.json").write_text(json.dumps({
        "root_rules":CORE_SCOPE_PREFIXES,
        "allowed_primary":list(sorted({origin(k) for k in scope_stats if origin(k)!="arena_other_LTS"})),
        "review_warning":"Cross-agent source SHA identity never implies plagiarism, direction of copying, or originality.",
        "github_archive_id_matching":"Git blob SHA-1 over exact live source bytes; path hints are NOT sufficient.",
        "semantic_status":"Heuristic discovery aids; not evidence of mathematical proof or novel contribution",
    },indent=2)+"\n")
    print(json.dumps(summary,indent=2))
    print("campaign top 10 by clean historical receipts:",[(r["campaign"],r["clean_historical_axiom_log_entries"]) for r in sorted(campaigns,key=lambda r:r["clean_historical_axiom_log_entries"],reverse=True)[:10]])
    print("top source hints:",[(r["source_path"],r["research_score_hint"]) for r in sorted(notable,key=lambda r:int(r["research_score_hint"]),reverse=True)[:5]])
    return summary

if __name__=="__main__":
    main()
