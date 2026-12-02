#!/usr/bin/env python3
"""Read-only, deterministic text-source backups of live BSD roots, for private GitHub."""
import csv,os,tarfile,gzip,hashlib,io,pathlib,json,datetime,re,collections
I=pathlib.Path('/root/work/gpt6-bsd-full-index-stage1/INDEX_STAGE1')
O=I/'snapshots';O.mkdir(exist_ok=True)
files=list(csv.DictReader(open(I/'PASS1_FILES.tsv',encoding='utf-8'),delimiter='\t'))
source_ext={'.lean','.md','.txt','.py','.sh','.gp','.json','.jsonl','.yaml','.yml','.toml','.tex','.bib','.csv','.tsv','.sage'}
receipt_ext={'.log','.out','.result','.sha256','.status','.check','.exit','.run'}
secret=re.compile(rb'-----BEGIN (?:OPENSSH|RSA|EC|DSA)? ?PRIVATE KEY-----|github_pat_[A-Za-z0-9_]{20,}|gh[pousr]_[A-Za-z0-9]{20,}|sk-[A-Za-z0-9]{24,}|AKIA[A-Z0-9]{16}|(?:OPENAI|ANTHROPIC|GITHUB|GH)_API_KEY\s*[:=]\s*["\x27]?[^\s\x22\x27]{12,}',re.I)
groups=collections.defaultdict(list); omissions=[];sensitive=[]
priority_arena={
 '/root/arena/slots/fable-bsd/.oma/formal-conjectures/FormalConjectures/Millennium/BSD.lean',
 '/root/arena/slots/claudek4/sweep/batch_460.lean',
 '/root/arena/slots/claudek4/sweep/batch_1370.lean',
}
for r in files:
 p=r['path'];ext=r['extension'];size=int(r['size'])
 if p.startswith('/root/work/shared/weakbsd-solve-gpt/'): group='GPT_SHARED'
 elif p.startswith('/root/claude-solve/'):group='CLAUDE_SOLVE'
 elif p.startswith('/root/arena/race2/'):group='ARENA_RACE2'
 elif p in priority_arena:group='ARENA_BSD_REFERENCES'
 else:continue
 if ext not in source_ext|receipt_ext and pathlib.Path(p).name not in ('SHA256SUMS','RECEIPTS_SHA256SUMS','MANIFEST','README','SENDBACKS.md'):
  continue
 if size>20_000_000: omissions.append({'path':p,'why':'source_or_receipt_over_20MB','size':size});continue
 try:
  with open(p,'rb') as f: content=f.read()
 except OSError as e:omissions.append({'path':p,'why':str(e)});continue
 h=hashlib.sha256(content).hexdigest()
 if r['sha256'] and r['sha256']!=h:
  omissions.append({'path':p,'why':'SHA256_CHANGED_SINCE_PASS1','pass1_sha':r['sha256'],'current_sha':h});continue
 if secret.search(content):
  sensitive.append({'path':p,'sha256':h,'reason':'PATTERN_DETECTED_PRIVATE_SECRET_NOT_PUBLISHED'});continue
 groups[group].append((p,content,h))
summary={}
for group,entries in groups.items():
 entries.sort(key=lambda x:x[0])
 target=O/f'{group}_SOURCE_AND_RECEIPTS_20261202.tar.gz'
 with open(target,'wb') as out, gzip.GzipFile(fileobj=out,filename='',mode='wb',mtime=0,compresslevel=7) as g,tarfile.open(fileobj=g,mode='w|') as t:
  for p,content,h in entries:
   ti=tarfile.TarInfo(name=p.lstrip('/'));ti.size=len(content);ti.mode=0o644;ti.mtime=0;ti.uid=0;ti.gid=0;ti.uname='';ti.gname=''
   t.addfile(ti,io.BytesIO(content))
 compressed=target.stat().st_size
 summary[group]={'file_count':len(entries),'uncompressed_bytes':sum(len(v) for _,v,_ in entries),'compressed_bytes':compressed,'archive_path':str(target),'archive_sha256':hashlib.sha256(target.read_bytes()).hexdigest()}
 with open(O/f'{group}_FILES.tsv','w',encoding='utf-8') as f:
  f.write('path\tsize\tsha256\n')
  for p,content,h in entries: f.write(f'{p}\t{len(content)}\t{h}\n')
with open(I/'ARCHIVE_SNAPSHOT_SUMMARY.json','w') as f:
 json.dump({'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'groups':summary,'omitted_count':len(omissions),'secret_exclusions':len(sensitive),'exclusions':omissions[:500],'sensitive_files_manifest':sensitive},f,indent=2)
print(json.dumps({'groups':summary,'omitted_count':len(omissions),'secret_exclusions':len(sensitive)},indent=2),flush=True)
