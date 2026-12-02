#!/usr/bin/env python3
"""Stage-1 derived indexes, deterministic compression, provenance and safety."""
import csv,json,hashlib,datetime,collections,re,pathlib,gzip,shutil
B=pathlib.Path('/root/work/gpt6-bsd-full-index-stage1');I=B/'INDEX_STAGE1'
a=json.loads((I/'PASS1_SUMMARY.json').read_text());b=json.loads((I/'PASS2_SUMMARY.json').read_text());c=json.loads((I/'ARCHIVE_SNAPSHOT_SUMMARY.json').read_text());repo=json.loads((I/'REPO_BASELINE_TREE.json').read_text())
files=list(csv.DictReader(open(I/'PASS1_FILES.tsv'),delimiter='\t'))
def tsv(p,fields,rows):
 with open(p,'w',encoding='utf-8',newline='') as h:
  w=csv.DictWriter(h,fieldnames=fields,delimiter='\t',extrasaction='ignore');w.writeheader()
  for x in rows:w.writerow(x)
# Actual historical log axiom-output observations, never a proof verdict.
proof=[]
pattern=re.compile(r"'([^']+)' depends on axioms: \[(.*?)\]",re.S)
allowed={'propext','Classical.choice','Quot.sound'}
for f in files:
 if not f['scope'].startswith(('shared/','claude/')) or f['extension'] not in ('.log','.out') or int(f['size'])>4_000_000:continue
 try:s=pathlib.Path(f['path']).read_text(errors='replace')
 except OSError:continue
 for name,printed in pattern.findall(s):
  axioms=sorted(x.strip() for x in printed.split(',') if x.strip())
  proof.append({'log_path':f['path'],'theorem':name,'printed_axioms':','.join(axioms),'standard_axioms_only':str(set(axioms)<=allowed),'log_has_sorryAx':str('sorryAx' in s),'log_has_error':str('error:' in s)})
tsv(I/'HISTORICAL_AXIOM_PRINTS.tsv',['log_path','theorem','printed_axioms','standard_axioms_only','log_has_sorryAx','log_has_error'],proof)
priority=[f for f in files if f['extension']=='.lean' and re.search(r'fam.?hb|farley|farey|height|neron|gross.?zagier|kolyvagin',f['path'],re.I)]
tsv(I/'PRIORITY_FILENAME_MATCHES.tsv',['path','size','mtime_ns','extension','kind','sha256','scope'],priority)
recovery=[f for f in files if re.search(r'fam.?hb|farley|farey41|fareylink|bridgefam|rankfam|height',f['path'],re.I)]
tsv(I/'FAMHB_FARLEY_FAREY_HEIGHT_REGISTER.tsv',['path','size','mtime_ns','extension','kind','sha256','scope'],recovery)
# Independent Git-object hash match to already populated Claude repository.
by_sha=collections.defaultdict(list)
for obj in repo['files']:by_sha[obj['git_blob_sha1']].append(obj['path'])
matches=[];scanned=0
for f in files:
 if f['kind']!='source' or not f['sha256'] or not f['scope'].startswith(('shared/','claude/')):continue
 scanned+=1
 try:raw=pathlib.Path(f['path']).read_bytes()
 except OSError:continue
 sha=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
 if sha in by_sha:matches.append({'server_path':f['path'],'sha256':f['sha256'],'github_paths':by_sha[sha],'git_blob_sha':sha})
(I/'REPO_CONTENT_MATCHES.json').write_text(json.dumps({'github_tree':repo['commitTreeSha'],'server_sources_examined':scanned,'rows_matching_repo_blobs':len(matches),'matches':matches},indent=2))
# Safely omit source excerpts from GitHub keyword indices.
for source,new,terms in [
 ('PASS1_TARGET_HITS.tsv','PASS1_TARGET_HITS_SAFE.tsv',['path','line','match']),
 ('PASS2_INDEPENDENT_TARGET_HITS.tsv','PASS2_TARGET_HITS_SAFE.tsv',['path','line','keyword'])]:
 with open(I/source,encoding='utf-8') as f: rows=csv.DictReader(f,delimiter='\t');tsv(I/new,terms,rows)
readme=f"""# Stage 1: complete scoped BSD source index, 2026-12-02

First independent pass: {a['file_count']:,} files, {a['lean_file_count']:,} Lean files, {a['source_files_sha256_count']:,} source SHA-256 hashes, {a['campaign_count']:,} work groups, {a['target_keyword_hits']:,} keyword-hit rows.
Second independent pass (GNU find with fresh stat and SHA-256): {b['pass2_file_count']:,} files; new {b['new_since_pass1']}, missing {b['missing_since_pass1']}, content changed {b['content_modified_since_pass1']}, metadata drift {b['metadata_drift_only']}.
Historical axiom-output log rows: {len(proof):,}. These are citations to log text, not newly verified kernel proofs.
Already in GitHub at index start: {len(repo['files'])} file blobs; exact bytes of {len(matches)} local source rows match some Git blob.
Source snapshots: {sum(g['file_count'] for g in c['groups'].values()):,} source/receipt files in 4 independently SHA-sealed tar.gz archives.

## FAMHB / FARLEY / FAREY / HEIGHT
No exact FAMHB or FARLEY named file has been conclusively identified. The actual live source directories bridgefam, rankfam, farey41 and fareylink exist and are indexed verbatim; FARLEY is not silently equated to Farey.
Height research is under FULL_BSD_NERON_TATE, FULL_BSD_NERON_TATE_GZ_NORMALIZED, FULL_BSD_DIRECT_GZK_STRIKE, and FEARLESS_TWIST_STRIKE among other paths.
The previously reported three missing pieces have unresolved identities. No fictional filenames or proofs are inserted. See the register TSV.

## Reproduction and scope
All sources were read only. The first pass was Python os.walk; the second was GNU find -P with separate SHA-256 passes, zero drift. Source hashes are in PASS1_FILES.tsv.gz, declarations/imports/#print-axioms markers in PASS1_DECLARATIONS.jsonl.gz, historical log theorem audits in HISTORICAL_AXIOM_PRINTS.tsv.gz and full file-path keyword hit references in compressed safe TSVs.
Scanned roots, directory exclusions, and limitations are in PASS1_SUMMARY.json. This scope intentionally omits vendored Mathlib .lake, .git internals, and more than 4 million unrelated generated LeftToSolve files across arena slots. Those are not falsely claimed recovered BSD source.
GitHub stage1 snapshot archives preserve original source and receipt text without compiling .olean artifacts. Original logs and proofs stay in their directories. Do not equate SHA-256 or absence of sorryAx in a text search with an accepted final theorem.
The literal unrestricted WeierstrassCurve.Affine.Rat.weakBSD theorem remains unproved here. Novelty search, paper publication, and renewed proof attack are separate stages.
"""
(I/'README_INDEX.md').write_text(readme)
(I/'MISSING_THREE_RECONCILIATION.md').write_text("""# Unresolved 3-piece recovery ledger
Exact names of the 3 allegedly missing modules have not been independently recovered from saved session transcripts.
FAMHB: no exact named source recovered; rankfam and bridgefam present.
FARLEY: no exact named source recovered; Farey proof families farey41 and fareylink present.
HEIGHT: numerous actual Neron-Tate, canonical height, height gap, and Heegner height modules present and hashed.
Never infer disappearance from lack of an exact filename; use the complete declaration/import index and historical receipt logs to establish identity.
""")
scriptdir=I/'scripts';scriptdir.mkdir(exist_ok=True)
for f in ('stage1_scan.py','stage1_pass2.py','stage1_snapshot.py','stage1_finalize.py'):shutil.copy2(B/f,scriptdir/f)
large=['PASS1_FILES.tsv','PASS1_DECLARATIONS.jsonl','PASS1_TARGET_HITS_SAFE.tsv','PASS2_FILES.tsv','PASS2_TARGET_HITS_SAFE.tsv','PASS1_DUPLICATE_SOURCES.jsonl','HISTORICAL_AXIOM_PRINTS.tsv','PRIORITY_FILENAME_MATCHES.tsv','FAMHB_FARLEY_FAREY_HEIGHT_REGISTER.tsv']
for f in large:
 with open(I/f,'rb') as raw,open(I/(f+'.gz'),'wb') as out,gzip.GzipFile(fileobj=out,filename='',mode='wb',mtime=0,compresslevel=7) as zip:
  while True:
   data=raw.read(1<<20)
   if not data:break
   zip.write(data)
manifest=[]
for p in sorted(I.rglob('*')):
 if not p.is_file() or p.name in ('INDEX_FILES_SHA256SUMS','INDEX_FILE_SIZES.json'):continue
 h=hashlib.sha256()
 with open(p,'rb') as f:
  for data in iter(lambda:f.read(1<<20),b''):h.update(data)
 manifest.append((h.hexdigest(),str(p.relative_to(I)),p.stat().st_size))
(I/'INDEX_FILES_SHA256SUMS').write_text(''.join(f'{h}  {name}\n' for h,name,size in manifest))
(I/'INDEX_FILE_SIZES.json').write_text(json.dumps([{'name':name,'sha256':h,'bytes':size} for h,name,size in manifest],indent=2))
print(json.dumps({'historical_axiom_prints':len(proof),'github_source_sha_matches':len(matches),'priority_filename_matches':len(priority),'snapshot_files':sum(g['file_count'] for g in c['groups'].values()),'manifest_items':len(manifest)},indent=2),flush=True)
