#!/usr/bin/env python3
"""Alternative HIERARCHICAL Lean 998-true-CM-coefficient assembler.
10 already-kernel-proved 25-coeff groups to each of four aggregators,
then the 4 aggregators to one exact all-q list. Structurally avoids
linear scans across 998 near-global expression rewrites.
"""
from pathlib import Path
import json
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_HARDCLOSE_20261201_1655'
indices=json.loads((D/'K5000_COEFF_TABLE_MANIFEST.json').read_text())['eligible_indices']
g={}
exec((ROOT/'Fearless2605Interval.py').read_text().split('T=S;pl,pu')[0],g)
a=g['a']
for j in range(4):
    groups=range(j*10,(j+1)*10)
    ns=indices[j*250:(j+1)*250]
    p=[(n,a[n]) for n in ns if a[n]>0]
    neg=[(n,-a[n]) for n in ns if a[n]<0]
    assert len(ns)==250 if j<3 else len(ns)==248
    s=''.join(f'import K5000Coeffs_{i:02d}\n' for i in groups)+'''import PairListSemantics
/-! Genuine gaussian CM exact 250-value list aggregation using only
ten separately compiled kernel-shard theorems; no numeric oracle. -/
namespace GPT6HardClose
open GPT6CoeffTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
'''
    s+=f'def k5AggIndex_{j:02d} : List ℕ := '+ ' ++\n  '.join(f'k5GroupIndex_{i:02d}' for i in groups)+'\n'
    s+=f'def k5AggPairs_{j:02d} : List (ℕ × ℤ) := '+ ' ++\n  '.join(f'k5GroupPairs_{i:02d}' for i in groups)+'\n'
    s+=f'def k5AggPos_{j:02d} : List (ℕ × ℕ) := ['+','.join(f'({n},{v})' for n,v in p)+']\n'
    s+=f'def k5AggNeg_{j:02d} : List (ℕ × ℕ) := ['+','.join(f'({n},{v})' for n,v in neg)+']\n'
    s+=f'''
theorem k5AggActual_{j:02d} :
    k5AggIndex_{j:02d}.map (fun n:ℕ =>
      (n,GPT6FastE2605.fastE2605Coeff1D n)) = k5AggPairs_{j:02d} := by
  simp only [k5AggIndex_{j:02d},k5AggPairs_{j:02d},List.map_append,
'''+',\n'.join('    '+f'k5GroupActual_{i:02d}' for i in groups)+''']

theorem k5AggPosExact_'''+f'{j:02d}'+''' :
    positivePairsOf k5AggPairs_'''+f'{j:02d}'+''' = k5AggPos_'''+f'{j:02d}'+''' := by decide
theorem k5AggNegExact_'''+f'{j:02d}'+''' :
    negativePairsOf k5AggPairs_'''+f'{j:02d}'+''' = k5AggNeg_'''+f'{j:02d}'+''' := by decide
#print axioms k5AggActual_'''+f'{j:02d}'+'''
#print axioms k5AggPosExact_'''+f'{j:02d}'+'''
#print axioms k5AggNegExact_'''+f'{j:02d}'+'''
end GPT6HardClose
'''
    (D/f'K5000Agg_{j:02d}.lean').write_text(s)
    print('AGG',j,'N',len(ns),'POS',len(p),'NEG',len(neg),'BYTES',len(s),flush=True)
s=''.join(f'import K5000Agg_{i:02d}\n' for i in range(4))+'''import K5000HornerData
import PairListSemantics
import Mathlib
/-! Fast top-level COMPLETE 998-value true Gaussian CM signed Fourier
table. All value lemmas consumed from 53 already-kernel checked peer
source modules, grouped 25x,10x,4x. No data axiom or native_decide. -/
namespace GPT6HardClose
open GPT6CoeffTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

def k5AllIndices : List ℕ := '''+' ++\n  '.join(f'k5AggIndex_{i:02d}' for i in range(4))+'''
def k5AllPairs : List (ℕ × ℤ) := '''+' ++\n  '.join(f'k5AggPairs_{i:02d}' for i in range(4))+'''

theorem k5AllActualCoefficients :
    k5AllIndices.map (fun n:ℕ =>
      (n,GPT6FastE2605.fastE2605Coeff1D n)) = k5AllPairs := by
  simp only [k5AllIndices,k5AllPairs,List.map_append,
    k5AggActual_00,k5AggActual_01,k5AggActual_02,k5AggActual_03]

theorem k5AllIndicesLength : k5AllIndices.length = 998 := by decide
theorem k5AllIndicesNoDup : k5AllIndices.Nodup := by
  have hidx : k5AllIndices =
      (List.range 5001).filter
        (fun n => 1 ≤ n ∧ n % 4 = 1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n) := by decide
  rw [hidx]
  exact List.Nodup.filter _ List.nodup_range

theorem k5AllPositiveMatchesHorner :
    GPT6CoeffTable.positivePairsOf k5AllPairs = k5PosPairs := by
  simp only [k5AllPairs, GPT6CoeffTable.positivePairs_append,
    k5AggPosExact_00,k5AggPosExact_01,k5AggPosExact_02,k5AggPosExact_03]
  decide

theorem k5AllNegativeMatchesHorner :
    GPT6CoeffTable.negativePairsOf k5AllPairs = k5NegPairs := by
  simp only [k5AllPairs, GPT6CoeffTable.negativePairs_append,
    k5AggNegExact_00,k5AggNegExact_01,k5AggNegExact_02,k5AggNegExact_03]
  decide

#print axioms k5AllActualCoefficients
#print axioms k5AllIndicesNoDup
#print axioms k5AllPositiveMatchesHorner
#print axioms k5AllNegativeMatchesHorner
end GPT6HardClose
'''
(D/'K5000CompleteActualTableHier.lean').write_text(s)
print('OUTPUT TOP',len(s),'bytes')
