#!/usr/bin/env python3
"""Read immutable source/receipt inventory; compile explicit proof routes against kernel metadata.
Historical logs are leads, not proof authorization. Only current successful replay and
standard axiom set qualify a route edge. Propositional premise debt is never erased by clean axioms.
"""
from pathlib import Path
import argparse, csv, hashlib, json, re, sys, itertools
D=Path(__file__).resolve().parent
OLD=Path('/root/work/stage2-pass5/outputs')
DELTA=Path('/root/work/stage2-pass6/CLAUDE_DEC3_DELTA.json')
STD={'propext','Classical.choice','Quot.sound'}
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def write(name,obj): (D/name).write_text(json.dumps(obj,indent=2,ensure_ascii=False,sort_keys=True)+'\n')
def rows(p):
    with p.open() as f: yield from csv.DictReader(f,delimiter='\t')
def inventory():
    sources={}
    for r in rows(OLD/'SOURCE_OCCURRENCES_MASTER_LEDGER.tsv'):
        h=r['source_sha256_stage1']
        if not h: continue
        v=sources.setdefault(h,{'paths':[],'scope':set(),'receipts':[]})
        v['paths'].append(r['source_path']); v['scope'].add(r['source_boundary'])
    for r in rows(OLD/'ARENA_SOLVE_ADDITIONAL_LEAN.tsv'):
        v=sources.setdefault(r['source_sha256'],{'paths':[],'scope':set(),'receipts':[]})
        v['paths'].append(r['original_path']); v['scope'].add('ARENA_SOLVE_EXTENSION')
    for r in json.loads(DELTA.read_text()):
        v=sources.setdefault(r['sha256'],{'paths':[],'scope':set(),'receipts':[]})
        if r['path'] not in v['paths']: v['paths'].append(r['path'])
        v['scope'].add('CLAUDE_DEC3_DELTA')
        v['receipts'].extend(r['logs'])
    for v in sources.values(): v['scope']=sorted(v['scope']); v['paths']=sorted(set(v['paths']))
    historic=list(rows(OLD/'RECEIPT_HIGH_SIGNAL_LEDGER.tsv'))+list(rows(OLD/'ARENA_SOLVE_ADDITIONAL_REPLAY_ENTRIES.tsv'))
    write('inventory.json',{'sources':sources,'historical_receipts':historic})
    return len(sources),len(historic)
def kernel_records():
    records={}
    for stem in ('index','continuation_index','threshold'):
        log=D/'receipts'/f'{stem}.log'; rc=D/'receipts'/f'{stem}.exit'
        if not log.exists() or not rc.exists() or rc.read_text().strip()!='0': continue
        for line in log.read_text().splitlines():
            if 'ROUTE_JSON ' not in line: continue
            try: r=json.loads(line.split('ROUTE_JSON ',1)[1])
            except json.JSONDecodeError: continue
            r['receipt_sha256']=sha(log); r['standard_only']=set(r['axioms'])<=STD
            records[r['name']]=r
    return records
# Each route is a curated semantic hyperedge, checked by an actual elaborated theorem.
# Inputs remain open until an accepted route produces them; no speculative source matches close debt.
EDGES=[
 {'id':'assemble','output':'BSD','inputs':['CONT','LOWER','UPPER'],'theorem':'BSDRoute.assemble'},
 {'id':'decompose_cont','output':'CONT','inputs':['BSD'],'theorem':'BSDRoute.decompose'},
 {'id':'decompose_lower','output':'LOWER','inputs':['BSD'],'theorem':'BSDRoute.decompose'},
 {'id':'decompose_upper','output':'UPPER','inputs':['BSD'],'theorem':'BSDRoute.decompose'},
 {'id':'corrected_modularity','output':'CONT','inputs':['MOD1'],'theorem':'BSDRoute.cont_of_modularity'},
 {'id':'old_modularity','output':'BSD','inputs':['MOD_FC','BAD_PRIME_FACTOR','RANK_EQUALITY'],'theorem':'Rat_weakBSD_of_inputs','blocked':'known malformed modularity formulation'},
]
def routes(records,target='BSD'):
    accepted=[e for e in EDGES if not e.get('blocked') and records.get(e['theorem'],{}).get('standard_only')]
    def expand(node,stack):
        if node in stack: return []
        result=[(frozenset([node]),())]
        for e in accepted:
            if e['output']!=node: continue
            children=[expand(p,stack|{node}) for p in e['inputs']]
            for combo in itertools.product(*children):
                debt=frozenset().union(*(c[0] for c in combo))
                proof=(e['id'],)+tuple(x for c in combo for x in c[1])
                result.append((debt,proof))
        return result
    rs=expand(target,set())
    # Direct unresolved target is not a research route.
    out=[{'debt':sorted(d),'edges':list(p),'unconditional':not d} for d,p in rs if p]
    frontier={'LOWER','UPPER','BSD','RANK_EQUALITY'}
    for r in out:
        r['research_debt']=[d for d in r['debt'] if d in frontier]
        r['formalization_debt']=[d for d in r['debt'] if d not in frontier]
    # Compare open conjectural obligations first. No numeric progress or probability estimates.
    out.sort(key=lambda r:(len(r['research_debt']),len(r['formalization_debt']),
        0 if 'MOD1' in r['debt'] else 1,len(r['edges']),r['debt']))
    return {'accepted_edges':accepted,'blocked_or_unverified':[e for e in EDGES if e not in accepted],
            'candidate_routes':out,'target':target,'closed':any(r['unconditional'] for r in out)}
def probes():
    p=D/'receipts'/'probe.log'; rc=D/'receipts'/'probe.exit'
    if not p.exists() or not rc.exists() or rc.read_text().strip()!='0': return []
    out=[]
    for l in p.read_text().splitlines():
        if 'PROBE_JSON ' in l:
            r=json.loads(l.split('PROBE_JSON ',1)[1])
            r['receipt_sha256']=sha(p)
            r['vacuous_fc_premise']=any('modularityConjecture E' in g for g in r.get('residual_goals',[]))
            r['unresolved']=bool(r.get('residual_goals'))
            out.append(r)
    return out

def find_candidates(query,limit=20):
    inv=json.loads((D/'inventory.json').read_text())
    terms=query.lower().split()
    out=[]
    for r in inv['historical_receipts']:
        name=r.get('theorem',''); path=r.get('heuristic_source_path') or r.get('associated_lean_source','')
        target=(name+' '+path).lower()
        score=sum(3*(t in name.lower())+(t in target) for t in terms)
        if score:
            out.append((score,name,path,r.get('log_path',''),r.get('standard_axioms_only','')))
    # Never authorize use by lexical match or historical receipt.
    out.sort(key=lambda r:(-r[0],r[1],r[2]))
    seen=set(); result=[]
    for score,name,path,log,standard in out:
        k=(name,path)
        if k in seen: continue
        seen.add(k);result.append({'name':name,'source':path,'historical_log':log,'score':score,'historical_standard_flag':standard,'status':'REPLAY_REQUIRED'})
        if len(result)>=limit: break
    return result

def main():
    a=argparse.ArgumentParser();a.add_argument('--inventory',action='store_true'); a.add_argument('--self-test',action='store_true'); a.add_argument('--find'); args=a.parse_args()
    if args.inventory: print('inventory',inventory())
    if args.self_test:
        assert not routes({})['closed']
        fake={e['theorem']:{'standard_only':True} for e in EDGES}
        r=routes(fake); assert not r['closed']; assert all('MOD_FC' not in x['debt'] for x in r['candidate_routes'])
        assert any(set(x['debt'])=={'MOD1','LOWER','UPPER'} for x in r['candidate_routes'])
        assert not any('BSD' in x['debt'] for x in r['candidate_routes'])
        print('self-tests PASS: no circular route, no malformed modularity route, no hypothesis laundering')
    if args.find: print(json.dumps(find_candidates(args.find),ensure_ascii=False,indent=2)); return
    k=kernel_records(); write('kernel_index.json',k)
    r=routes(k);r['kernel_probes']=probes()
    if args.self_test and r['kernel_probes']:
        by={p['candidate']:p for p in r['kernel_probes']}
        assert by['BSDRoute.assemble']['residual_goals']==['BSDRoute.Cont E','BSDRoute.Lower E','BSDRoute.Upper E']
        assert by['BSDRoute.assemble_modularity']['residual_goals']==['modularity1 E','BSDRoute.Lower E','BSDRoute.Upper E']
        assert by['fc_route_collapses']['vacuous_fc_premise']
        assert by['Rat_weakBSD_of_inputs']['vacuous_fc_premise']
        assert not by['BSDRoute.decompose']['applied']
        assert not r['closed']
        print('live residual assertions PASS')
    write('route_report.json',r)
    print(json.dumps({'kernel_records':len(k),**r},ensure_ascii=False,indent=2))
if __name__=='__main__':main()
