#!/usr/bin/env python3
"""Hard-close E2605 actual 5000 Fourier coefficient table.
Construct ~40 tiny group lemmas REUSING ACTUAL LEAN KERNEL PROOFS
already completed by peer for 1<=n<=5000. Then all-groups assembler.
No recomputing Gaussian lattice, no native_decide, no fake axioms.
"""
from pathlib import Path
import re, json
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_HARDCLOSE_20261201_1655'
P=ROOT/'GPT6_CLOSURE_HARNESS_20261201_1535'
g={}
exec((ROOT/'Fearless2605Interval.py').read_text().split('T=S;pl,pu')[0],g)
coeff=g['a']
elig=[n for n in range(1,5001) if n%4==1 and n%5!=0 and n%521!=0]
assert len(elig)>900,(len(elig),elig[-3:])
source={}
for kind in ['1000','5000']:
    for path in sorted(P.glob(f'Coeff{kind}Shard_*.lean')):
        names=re.findall(r'^theorem coeff_(\d+) : GPT6FastE2605\.fastE2605Coeff1D \d+ = \((-?\d+):ℤ\)',path.read_text(),re.M)
        assert names,(path.name,'NO COEFF')
        for n,val in names:
            n=int(n);val=int(val)
            assert n not in source,n
            assert coeff[n]==val,(n,coeff[n],val)
            source[n]=(path.stem,f'GPT6Coeff{kind}.coeff_{n}',val)
missing=set(elig)-set(source)
assert not missing,(len(missing),sorted(missing)[:20])
assert len(elig)==len(source),(len(elig),len(source))
print('SUPPORTED_ACTUAL_K5000',len(elig),'TRUE_NONZERO',sum(coeff[n]!=0 for n in elig),'VALIDATED_EXISTING_PEER_THEOREMS',len(source),'PEER_FILES',len({x[0] for x in source.values()}),flush=True)
GROUP=25
chunks=[elig[j:j+GROUP] for j in range(0,len(elig),GROUP)]
for j, ns in enumerate(chunks):
    imports=sorted({source[n][0] for n in ns})
    s=''.join(f'import {p}\n' for p in imports)
    s+=f'''/-! K5000 kernel assembly group {j:02d}: exactly {len(ns)}
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_{j:02d} : List ℕ := ['''+','.join(str(n) for n in ns)+''']
def k5GroupPairs_{j:02d} : List (ℕ × ℤ) := ['''+','.join(f'({n},{coeff[n]})' for n in ns)+''']

theorem k5GroupActual_{j:02d} :
  k5GroupIndex_{j:02d}.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_{j:02d} := by
  simp only [k5GroupIndex_{j:02d}, k5GroupPairs_{j:02d},
    List.map_cons, List.map_nil,
'''+',\n'.join('    '+source[n][1] for n in ns)+''']

#print axioms k5GroupActual_'''+f'{j:02d}'+'''
end GPT6HardClose
'''
    (D/f'K5000Coeffs_{j:02d}.lean').write_text(s.replace('{j:02d}',f'{j:02d}'))
# main all-groups assembler
allImports=''.join(f'import K5000Coeffs_{j:02d}\n' for j in range(len(chunks)))
s=allImports+'''import PairListSemantics
import K5000HornerData
import Mathlib
/-! Genuine COMPLETE original E2605 L-function coefficient table
n≤5000 (eligible support); each value obtained from previously
kernel-verified Gaussian CM peer shards. Prove signed exponent/weight
polynomial list identity exact for ALL real q, not sampled values.
-/
namespace GPT6HardClose
open GPT6CoeffTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
def k5AllIndices : List ℕ := '''+' ++\n  '.join(f'k5GroupIndex_{j:02d}' for j in range(len(chunks)))+'''
def k5AllPairs : List (ℕ × ℤ) := '''+' ++\n  '.join(f'k5GroupPairs_{j:02d}' for j in range(len(chunks)))+'''

theorem k5AllActualCoefficients :
    k5AllIndices.map (fun n:ℕ =>
      (n,GPT6FastE2605.fastE2605Coeff1D n)) = k5AllPairs := by
  simp only [k5AllIndices,k5AllPairs,List.map_append,
'''+',\n'.join('    '+f'k5GroupActual_{j:02d}' for j in range(len(chunks)))+''']

theorem k5AllIndicesLength : k5AllIndices.length = '''+str(len(elig))+''' := by decide
theorem k5AllIndicesNoDup : k5AllIndices.Nodup := by decide
theorem k5AllPositiveMatchesHorner :
    GPT6CoeffTable.positivePairsOf k5AllPairs =
      k5PosPairs := by decide
theorem k5AllNegativeMatchesHorner :
    GPT6CoeffTable.negativePairsOf k5AllPairs =
      k5NegPairs := by decide

#print axioms k5AllActualCoefficients
#print axioms k5AllIndicesNoDup
#print axioms k5AllPositiveMatchesHorner
#print axioms k5AllNegativeMatchesHorner
end GPT6HardClose
'''
(D/'K5000CompleteActualTable.lean').write_text(s)
(D/'K5000_COEFF_TABLE_MANIFEST.json').write_text(json.dumps({'status':'Untrusted generation, source Lean checked previous peer coefficients','K':5000,'eligible_count':len(elig),'group_count':len(chunks),'peer_source_module_count':len({source[n][0] for n in elig}),'eligible_indices':elig},separators=(',',':'))+'\n')
print('GENERATED',len(chunks),'groups','ASSEMBLER',len(s),'bytes',flush=True)
