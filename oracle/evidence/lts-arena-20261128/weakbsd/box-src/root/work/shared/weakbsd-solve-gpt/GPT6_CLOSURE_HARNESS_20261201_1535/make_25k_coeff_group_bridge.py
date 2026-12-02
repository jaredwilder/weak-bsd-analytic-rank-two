import csv,re,pathlib,json
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
a={int(r['n']):int(r['an']) for r in csv.DictReader(open('/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320/E2605_coefficients_100k_nonzero.csv'))}
shards=[(f'Coeff1000Shard_{i:03}','GPT6Coeff1000') for i in range(13)]
shards +=[(f'Coeff5000Shard_{i:03}','GPT6Coeff5000') for i in range(40)]
shards +=[(f'Coeff25000Shard_{i:03}','GPT6Coeff25000') for i in range(167)]
assert len(shards)==220
bigids=[]
for m,namespace in shards:
    src=(D/f'{m}.lean').read_text()
    ids=[int(x) for x in re.findall(r'^theorem coeff_(\d+) :',src,re.M)]
    assert ids ==sorted(ids)
    bigids.extend(ids)
assert len(bigids)==4991 and bigids ==[n for n in range(1,25001) if n%4==1 and n%5!=0 and n%521!=0]
G=5
for b in range((len(shards)+G-1)//G):
 c=shards[G*b:G*b+G]
 bnames=[x[0] for x in c]
 ids=[];lemmas=[]
 for m,namespace in c:
    ns=[int(x) for x in re.findall(r'^theorem coeff_(\d+) :',(D/f'{m}.lean').read_text(),re.M)]
    ids.extend(ns)
    lemmas.extend([f'{namespace}.coeff_{n}' for n in ns])
 code=[*(f'import {m}' for m in bnames),
 f'/-! 25K coefficient group {b:03}: {len(ids)} INDEPENDENT TRUE CM kernel lemmas,',
 'combined into one exact executable List equality without recomputing',
 'the one-dimensional Gaussian lattice. No external data assumptions. -/',
 'namespace GPT6CoeffCertified25K',
 'set_option maxHeartbeats 100000000',
 'set_option maxRecDepth 20000',
 f'def groupIndices_{b:03} : List ℕ := ['+','.join(map(str,ids))+']',
 f'def groupPairs_{b:03} : List (ℕ × ℤ) := ['+','.join(f'({n},{a.get(n,0)})' for n in ids)+']',
 f'theorem groupMatches_{b:03} :',
 f'   (groupIndices_{b:03}.map (fun n => (n,GPT6FastE2605.fastE2605Coeff1D n))) = groupPairs_{b:03} := by',
 f'  simp only [groupIndices_{b:03}, groupPairs_{b:03}, List.map_cons, List.map_nil,',
 ]
 code += [f'    {lemma}'+(',' if i<len(lemmas)-1 else ']') for i,lemma in enumerate(lemmas)]
 code += [f'#print axioms groupMatches_{b:03}', 'end GPT6CoeffCertified25K','']
 (D/f'CoeffGroup25K_{b:03}.lean').write_text('\n'.join(code))
(D/'CoeffGroups25KManifest.json').write_text(json.dumps({'shards':len(shards),'groups':len(shards)//G,'total_coefficients':len(bigids),'all_indices':bigids,'group_size':G},indent=2))
print('GENERATED',len(shards)//G,'groups',len(bigids),'all genuine integer coefficients through25000')
