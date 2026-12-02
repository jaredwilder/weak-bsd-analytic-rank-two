#!/usr/bin/env python3
"""Read-only Stage 1 inventory. No source modifications. Python stdlib only."""
import os,sys,json,hashlib,datetime,re,collections,subprocess,csv,stat,zipfile
from pathlib import Path
UTC=datetime.timezone.utc
NOW=datetime.datetime.now(UTC).isoformat()
BASE=Path('/root/work/gpt6-bsd-full-index-stage1')
OUT=BASE/'INDEX_STAGE1'
OUT.mkdir(parents=True,exist_ok=True)
CANON=[
 Path('/root/work/shared/weakbsd-solve-gpt'),
 Path('/root/claude-solve'),
 Path('/root/arena/race2'),
]
pattern_dir=re.compile(r'bsd|gzk|heegner|koly|farey|height|fable|analytic|rankone|rankthree',re.I)
for p in sorted(Path('/root/work').iterdir()):
 if p.is_dir() and pattern_dir.search(p.name) and not p.is_symlink() and p not in CANON and p != BASE: CANON.append(p)
# Scanner covers all non-generated source in every agent slot; excludes large
# LeftToSolve multi-million generated proofs/reductions/statements and vendored deps.
for slot in sorted(Path('/root/arena/slots').iterdir()):
 if slot.is_dir() and not slot.is_symlink(): CANON.append(slot)
CANON.append(Path('/root/arena/slots/fable-bsd/.oma/formal-conjectures/FormalConjectures/Millennium'))
EXCLUDED={'.git','.lake','node_modules','__pycache__','.next','target','dist','build','.cache','.pnpm-store','bower_components'}
SLOTS=str(Path('/root/arena/slots'))+'/'
GENERATED={'proofs','reductions','statements'}
TEXT_EXT={'.lean','.md','.txt','.py','.sh','.gp','.json','.jsonl','.yaml','.yml','.toml','.tex','.bib','.csv','.tsv','.html','.js','.ts','.r','.sage','.ipynb','.log','.out','.status','.check','.exit','.run'}
SOURCE_EXT={'.lean','.md','.txt','.py','.sh','.gp','.json','.jsonl','.yaml','.yml','.toml','.tex','.bib','.csv','.tsv','.sage'}
CODE_PAT=re.compile(r'^\s*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*(?:theorem|lemma|example|def|abbrev|structure|class|axiom|instance|inductive|opaque)\s+([A-Za-z0-9_\u00A0-\uffff.]+)',re.M)
IMPORT_PAT=re.compile(r'^import\s+(.+)$',re.M)
AXIOM_PAT=re.compile(r'^#print axioms\s+(\S+)',re.M)
PROOF_BAD=re.compile(r'\b(sorry|sorryAx|admit|native_decide|axiom)\b')
HIT_PAT=re.compile(r'(fam[-_ ]?hb|farley|farey|height|neron|gross.zagier|kolyvagin|heegner|bsd|weakbsd|first.moment|h1_|analytic.rank|fricke|sha256|selmer)',re.I)
FAM_PAT=re.compile(r'fam[-_ ]?hb|farley|farey|bridgefam|rankfam',re.I)
files=[]; decl=[]; hits=[]; directories=collections.Counter(); campaign=collections.defaultdict(lambda:collections.Counter()); err=[]
duplicates=collections.defaultdict(list); archive=[]
size_limit=20_000_000; source_count=0; raw_count=0
def sha(p):
 h=hashlib.sha256()
 with open(p,'rb') as f:
  for c in iter(lambda:f.read(1024*1024),b''): h.update(c)
 return h.hexdigest()
def campaign_id(p):
 t=str(p)
 if '/root/work/shared/weakbsd-solve-gpt/' in t:
  return 'shared/'+p.relative_to('/root/work/shared/weakbsd-solve-gpt').parts[0]
 if '/root/claude-solve/' in t:
  return 'claude/'+p.relative_to('/root/claude-solve').parts[0]
 if '/root/arena/slots/' in t:
  return 'arena/'+p.relative_to('/root/arena/slots').parts[0]
 if '/root/arena/race2/' in t: return 'arena/race2'
 if '/root/work/' in t: return 'work/'+p.relative_to('/root/work').parts[0]
 return 'other'
def walk(root):
 for dirname, dirs, names in os.walk(root,followlinks=False):
  dirs.sort();names.sort()
  dirs[:]=[d for d in dirs if d not in EXCLUDED and not (dirname.startswith(SLOTS) and d in GENERATED) and not (dirname.startswith(SLOTS) and d=='.oma') and d!='_tmp']
  # Explicit inclusion of Millennium source is separate CANON root.
  for n in names:yield Path(dirname)/n
def scan():
 global source_count,raw_count
 seen=set()
 for root in CANON:
  if not root.exists():err.append({'root':str(root),'error':'not-found'});continue
  for p in walk(root):
   if str(p) in seen:continue
   seen.add(str(p))
   try:
    st=p.lstat()
    if not stat.S_ISREG(st.st_mode): continue
   except OSError as e:err.append({'path':str(p),'error':str(e)});continue
   ext=p.suffix.lower();kind='source' if ext in SOURCE_EXT else ('text' if ext in TEXT_EXT else 'binary')
   row={'path':str(p),'size':st.st_size,'mtime_ns':st.st_mtime_ns,'extension':ext,'kind':kind,'sha256':'','scope':campaign_id(p)}
   raw_count+=1
   campaign[row['scope']]['files']+=1
   campaign[row['scope']]['bytes']+=st.st_size
   if ext=='.lean':campaign[row['scope']]['lean']+=1
   try:
    if kind=='source' and st.st_size<=size_limit:
      row['sha256']=sha(p);source_count+=1
      duplicates[(row['sha256'],st.st_size)].append(str(p))
    elif kind=='text' and st.st_size<=2_000_000:
      row['sha256']=sha(p)
   except OSError as e:err.append({'path':str(p),'error':'sha '+str(e)})
   files.append(row)
   if st.st_size > 4_000_000 or ext not in TEXT_EXT:continue
   try:
    content=p.read_text(encoding='utf-8',errors='replace')
   except OSError as e:err.append({'path':str(p),'error':'read '+str(e)});continue
   declarations=CODE_PAT.findall(content) if ext=='.lean' else []
   imports=IMPORT_PAT.findall(content) if ext=='.lean' else []
   audits=AXIOM_PAT.findall(content) if ext=='.lean' else []
   flag=sorted(set(PROOF_BAD.findall(content)))
   if ext=='.lean':
    decl.append({'path':str(p),'declarations':declarations[:2000],'declaration_total':len(declarations),'imports':imports[:2000],'axiom_checks':audits[:2000],'diagnostic_flag_terms':flag,'sha256':row['sha256']})
   # No assumptions from filename: report literal keyword hits. Keep lines short, no secrets.
   if HIT_PAT.search(str(p)) or HIT_PAT.search(content[:50000]):
    count=0
    for i,line in enumerate(content.splitlines(),1):
      if HIT_PAT.search(line) and (count<90 or FAM_PAT.search(line)):
       hits.append({'path':str(p),'line':i,'match':','.join(sorted(set(x.lower() for x in HIT_PAT.findall(line))))[:150],'excerpt':line[:250]})
       count+=1
       if count>=120:break
   if ext=='.zip' and st.st_size<50_000_000:
    try:
     with zipfile.ZipFile(p) as z:
      archive.append({'path':str(p),'members':len(z.infolist()),'sample':[x.filename for x in z.infolist()[:100]]})
    except Exception as e: err.append({'path':str(p),'error':'zip '+str(e)})
def dump_tsv(path,columns,rows):
 with open(path,'w',encoding='utf-8',newline='') as f:
  writer=csv.DictWriter(f,fieldnames=columns,delimiter='\t',extrasaction='ignore');writer.writeheader()
  for r in rows:writer.writerow({c:r.get(c,'') for c in columns})
def dump_jsonl(path,rows):
 with open(path,'w',encoding='utf-8') as f:
  for x in rows:f.write(json.dumps(x,ensure_ascii=False,sort_keys=True)+'\n')
scan()
files.sort(key=lambda r:r['path'])
decl.sort(key=lambda r:r['path'])
hits.sort(key=lambda r:(r['path'],r['line']))
dump_tsv(OUT/'PASS1_FILES.tsv',['path','size','mtime_ns','extension','kind','sha256','scope'],files)
dump_jsonl(OUT/'PASS1_DECLARATIONS.jsonl',decl)
dump_tsv(OUT/'PASS1_TARGET_HITS.tsv',['path','line','match','excerpt'],hits)
camp=[{'campaign':name,'files':x['files'],'lean':x['lean'],'bytes':x['bytes']} for name,x in sorted(campaign.items())]
dump_tsv(OUT/'PASS1_CAMPAIGNS.tsv',['campaign','files','lean','bytes'],camp)
dump_jsonl(OUT/'PASS1_DUPLICATE_SOURCES.jsonl',
 [{'sha256':k[0],'size':k[1],'paths':v[:100],'count':len(v)} for k,v in sorted(duplicates.items(),key=lambda x:-len(x[1])) if len(v)>1])
dump_jsonl(OUT/'PASS1_PROBLEMS.jsonl',err)
dump_jsonl(OUT/'PASS1_ARCHIVES.jsonl',archive)
summary={
 'created_utc':NOW,'roots':[str(x) for x in CANON],
 'file_count':len(files),'source_files_sha256_count':source_count,
 'lean_file_count':sum(x['lean'] for x in campaign.values()),
 'declarations':sum(x['declaration_total'] for x in decl),
 'axiom_check_markers':sum(len(x['axiom_checks']) for x in decl),
 'target_keyword_hits':len(hits),'campaign_count':len(camp),
 'duplicate_source_groups':sum(len(v)>1 for v in duplicates.values()),
 'errors':len(err),
 'excluded_dirs':sorted(EXCLUDED|GENERATED|{'.oma (except explicit Millennium)', 'LTS generated 4M proof/reduction/statement stores'}),
 'limitations':['A source containing the word sorry in a comment is not a failed theorem; this is a textual index only.','Compiled .olean are indexed by path and metadata, not content hashes.','Prior-agent git histories and symlink copies are not traversed, for provenance and deduplication.','FAMHB/FARLEY may be an internal name not matching a file; lexical matches are not identity guarantees.','Live writes can change paths during scanning; independent pass 2 records such changes.']
}
(OUT/'PASS1_SUMMARY.json').write_text(json.dumps(summary,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(summary,indent=2),flush=True)
