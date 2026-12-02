#!/usr/bin/env python3
"""Independent GNU find / os.stat / SHA256 reconciliation against Stage 1 pass 1."""
import os,subprocess,csv,json,hashlib,datetime,collections,re,stat,pathlib
BASE=pathlib.Path('/root/work/gpt6-bsd-full-index-stage1/INDEX_STAGE1')
first=json.loads((BASE/'PASS1_SUMMARY.json').read_text())
roots=first['roots'];excluded=['.git','.lake','node_modules','__pycache__','.next','target','dist','build','.cache','.pnpm-store','bower_components']
sources={'.lean','.md','.txt','.py','.sh','.gp','.json','.jsonl','.yaml','.yml','.toml','.tex','.bib','.csv','.tsv','.sage'}
def sha(p):
 h=hashlib.sha256()
 with open(p,'rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''): h.update(b)
 return h.hexdigest()
def iter_paths(root):
 avoid=excluded[:]
 if root.startswith('/root/arena/slots/') and '/.oma/' not in root: avoid+=['proofs','reductions','statements','.oma']
 cmd=['find','-P',root,'(', '-type','d','(']
 for k,v in enumerate(avoid):
  if k: cmd+=['-o']
  cmd+=['-name',v]
 cmd+=[')',')','-prune','-o','-type','f','-print0']
 p=subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
 buf=b''
 while True:
  x=p.stdout.read(1024*256)
  if not x:break
  buf+=x
  ss=buf.split(b'\0')
  buf=ss.pop()
  for f in ss:
   if f:yield os.fsdecode(f)
 stderr=p.stderr.read().decode(errors='replace');status=p.wait()
 if status or stderr:print('FIND_WARNING',root,status,stderr[:1000],flush=True)
files={}
for root in roots:
 if not pathlib.Path(root).exists():continue
 for p in iter_paths(root):
  if p in files:continue
  try:
   st=os.stat(p,follow_symlinks=False)
   if not stat.S_ISREG(st.st_mode):continue
  except OSError:continue
  ext=pathlib.Path(p).suffix.lower()
  row={'path':p,'size':st.st_size,'mtime_ns':st.st_mtime_ns,'sha256':'','extension':ext}
  if ext in sources and st.st_size<=20_000_000:
   try:row['sha256']=sha(p)
   except OSError: row['sha256']='HASH_ERROR'
  files[p]=row
before={}
with open(BASE/'PASS1_FILES.tsv',encoding='utf-8') as f:
 for x in csv.DictReader(f,delimiter='\t'):before[x['path']]=x
new=sorted(set(files)-set(before));missing=sorted(set(before)-set(files))
modified=sorted(p for p in (set(files)&set(before)) if (int(before[p]['size'])!=files[p]['size'] or (before[p]['sha256'] and files[p]['sha256'] and before[p]['sha256']!=files[p]['sha256'])))
metadata_drift=sorted(p for p in (set(files)&set(before)) if (p not in modified and int(before[p]['mtime_ns'])!=files[p]['mtime_ns']))
with open(BASE/'PASS2_FILES.tsv','w',encoding='utf-8',newline='') as f:
 w=csv.DictWriter(f,fieldnames=['path','size','mtime_ns','extension','sha256'],delimiter='\t');w.writeheader()
 for p in sorted(files):w.writerow(files[p])
with open(BASE/'PASS2_DIFF.json','w',encoding='utf-8') as f:
 json.dump({'pass1':len(before),'pass2':len(files),'new':new[:10000],'missing':missing[:10000],'modified':modified[:10000],'metadata_only_drift':metadata_drift[:10000],'new_count':len(new),'missing_count':len(missing),'modified_count':len(modified),'metadata_only_drift_count':len(metadata_drift)},f,indent=2)
# Independently scan high-priority FAMHB/FAREY/FARLEY / exact original target by grep
needle=re.compile(r'fam.?hb|farley|farey|weakbsd|weak.bsd|heegner|gross.?zagier|kolyvagin|canonicalheight|neron.?tate|sha256',re.I)
keyword_rows=[];source_files=0
for p,rec in sorted(files.items()):
 if rec['extension'] not in sources or rec['size']>4_000_000:continue
 source_files+=1
 try:
  with open(p,encoding='utf-8',errors='replace') as f:
   for line_no,line in enumerate(f,1):
    if needle.search(line):
     keyword_rows.append({'path':p,'line':line_no,'keyword':','.join(sorted({q.lower() for q in needle.findall(line)}))[:120],'excerpt':line[:160].rstrip('\n')})
     if len(keyword_rows)>=200000:break
 except OSError:continue
 if len(keyword_rows)>=200000:break
with open(BASE/'PASS2_INDEPENDENT_TARGET_HITS.tsv','w',encoding='utf-8',newline='') as f:
 w=csv.DictWriter(f,fieldnames=['path','line','keyword','excerpt'],delimiter='\t');w.writeheader();w.writerows(keyword_rows)
summary={'pass2_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'pass1_file_count':len(before),'pass2_file_count':len(files),'source_files_reopened':source_files,'keyword_hit_count':len(keyword_rows),'new_since_pass1':len(new),'missing_since_pass1':len(missing),'content_modified_since_pass1':len(modified),'metadata_drift_only':len(metadata_drift),'important_liveness_note':'Server proof agents continue working; any drift is not automatically data loss.','pass2_method':'GNU find -P independent filesystem traversal, stat and fresh Python SHA256; text re-opened separately from pass1.'}
(BASE/'PASS2_SUMMARY.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2),flush=True)
