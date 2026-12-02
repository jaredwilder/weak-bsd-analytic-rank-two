import os, pathlib, hashlib, json, re, collections, datetime, shutil
W=pathlib.Path(__file__).parent
D=W.parent
A=pathlib.Path('/root/arena')
F=A/'slots/fable-bsd/.oma/formal-conjectures'
sources=[('gpt',D),('claude-solve',A/'solve'),('claude-race2',A/'race2'),('reductions',A/'slots/fable-bsd/reductions'),('proofs',A/'slots/fable-bsd/proofs'),('private',F/'FormalConjectures/WeakBSDPriv'),('independent-replay',pathlib.Path('/root/work/weakbsd-review/priority-audit-20261130'))]
exts={'.lean','.log','.out','.md','.txt','.json','.jsonl','.py','.sh','.cpp','.tsv','.exit','.toml'}
rows=[]; receipts=[]; declarations=[]; byhash=collections.defaultdict(list); clean=collections.defaultdict(list)
allowed={'propext','Classical.choice','Quot.sound'}
for label,root in sources:
 for p in sorted(root.rglob('*')):
  if not p.is_file() or p.is_symlink() or W in p.parents: continue
  if label in {'reductions','proofs'} and 'weakbsd' not in p.name.lower(): continue
  if p.suffix not in exts and 'SHA256' not in p.name: continue
  if p.stat().st_size>30_000_000: continue
  if any(s in p.parts for s in ('.git','.lake','node_modules','__pycache__')): continue
  data=p.read_bytes(); sha=hashlib.sha256(data).hexdigest(); rel=str(p.relative_to(root))
  dst=W/'objects'/sha[:2]/sha
  dst.parent.mkdir(parents=True,exist_ok=True)
  if not dst.exists(): dst.write_bytes(data)
  st=p.stat(); row={'scope':label,'path':str(p),'relative':rel,'sha256':sha,'bytes':len(data),'mtime_ns':st.st_mtime_ns}
  rows.append(row); byhash[sha].append(str(p))
  if p.suffix not in {'.lean','.log','.out','.txt'}: continue
  s=data.decode('utf-8','replace')
  if p.suffix=='.lean':
   for m in re.finditer(r'(?m)^\s*(?:(?:private|protected|noncomputable|public|local)\s+)*(theorem|lemma|def|axiom|instance|abbrev)\s+([^\s(:{\[]+)',s):
    declarations.append({'name':m[2],'kind':m[1],'path':str(p),'sha256':sha,'line':s.count('\n',0,m.start())+1})
  else:
   err=bool(re.search(r'(?m)(?:^|:\d+:\d+: )error:',s))
   for n,ax in re.findall(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]",s):
    a=set(filter(None,ax.split(', ')))
    status='ADMITTED' if 'sorryAx' in a else 'NONSTANDARD' if a-allowed else 'CLEAN_AXIOMS_WITH_OTHER_ERRORS' if err else 'CLEAN_AXIOMS'
    rr={'name':n,'axioms':sorted(a),'status':status,'log':str(p),'sha256':sha,'log_has_error':err}
    receipts.append(rr)
    if status=='CLEAN_AXIOMS': clean[n].append(rr)
   for n in re.findall(r"'([^'\n]+)' does not depend on any axioms",s):
    rr={'name':n,'axioms':[],'status':'CLEAN_AXIOMS_WITH_OTHER_ERRORS' if err else 'CLEAN_AXIOMS','log':str(p),'sha256':sha,'log_has_error':err}
    receipts.append(rr)
    if not err: clean[n].append(rr)
for name,records in [('FILES',rows),('DECLARATIONS',declarations),('RECEIPTS',receipts)]:
 (W/(name+'.jsonl')).write_text(''.join(json.dumps(x,ensure_ascii=False)+'\n' for x in records))
(W/'CLEAN_NAME_INDEX.json').write_text(json.dumps(clean,ensure_ascii=False,indent=2))
(W/'SHA256SUMS').write_text(''.join(f'{h}  objects/{h[:2]}/{h}\n' for h in sorted(byhash)))
summary={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'files':len(rows),'unique_objects':len(byhash),'source_declaration_occurrences':len(declarations),'receipt_occurrences':len(receipts),'distinct_clean_audited_names':len(clean),'by_scope':dict(collections.Counter(r['scope'] for r in rows)),'receipt_status':dict(collections.Counter(r['status'] for r in receipts)),'limitations':'Snapshot of enumerated directories, not all private agent transcripts; log name counts are not unique mathematical theorems; clean axioms do not discharge explicit hypotheses; historical logs not recompiled by ledger.'}
(W/'SUMMARY.json').write_text(json.dumps(summary,indent=2)); print(json.dumps(summary,indent=2))
