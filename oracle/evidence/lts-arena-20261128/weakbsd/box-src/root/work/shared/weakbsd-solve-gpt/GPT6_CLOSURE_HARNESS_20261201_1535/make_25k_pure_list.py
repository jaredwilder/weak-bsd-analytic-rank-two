import csv,pathlib
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
a={int(r['n']):int(r['an']) for r in csv.DictReader(open('/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320/E2605_coefficients_100k_nonzero.csv'))}
ids=[n for n in range(1,25001) if n%4==1 and n%5!=0 and n%521!=0]
assert len(ids)==4991
code=['import CMHorner25KData','import FinitePolynomialListBridge','/-! PURE ARITHMETIC receipt: the 4991 candidate indices and their signed',
'candidate values from untrusted CSV are verified to match the exact',
'25k modular support and exact sparse-gap encoding. NO actual elliptic',
'coefficient matching is assumed or claimed by this file. Coefficient',
'matching is separately kernel checked in 220 imported numerical shards. -/',
'namespace GPT6CoeffTableData25K','set_option maxHeartbeats 0','set_option maxRecDepth 20000','',
'def candidateIndices : List ℕ := ['+','.join(map(str,ids))+']',
'def candidatePairs : List (ℕ × ℤ) := ['+','.join(f'({n},{a.get(n,0)})' for n in ids)+']',
'', 'def expectedIndices : List ℕ :=',
'  (List.range 25001).filter (fun n => 1 ≤ n ∧ n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)',
'', 'def positivePairsOf (L : List (ℕ × ℤ)) : List (ℕ × ℕ) :=',
'  L.filterMap (fun p => if 0 < p.2 then some (p.1,p.2.toNat) else none)',
'', 'def negativePairsOf (L : List (ℕ × ℤ)) : List (ℕ × ℕ) :=',
'  L.filterMap (fun p => if p.2 < 0 then some (p.1,(-p.2).toNat) else none)',
'', 'theorem all_supported_indices_exact : candidateIndices = expectedIndices := by decide +kernel',
'', 'theorem all_positive_sparse_data_exact :',
'    positivePairsOf candidatePairs =',
'    GPT6FixedPoint.decodeGaps 1 GPT6Fast25K.posHornerWeights25K := by decide +kernel',
'', 'theorem all_negative_sparse_data_exact :',
'    negativePairsOf candidatePairs =',
'    GPT6FixedPoint.decodeGaps 9 GPT6Fast25K.negHornerWeights25K := by decide +kernel',
'', 'theorem candidate_index_nodup : candidateIndices.Nodup := by',
'  rw [all_supported_indices_exact]',
'  exact List.Nodup.filter _ List.nodup_range',
'', '#print axioms all_supported_indices_exact',
'#print axioms all_positive_sparse_data_exact',
'#print axioms all_negative_sparse_data_exact',
'end GPT6CoeffTableData25K','']
(D/'CoefficientData25K.lean').write_text('\n'.join(code))
print('GENERATED',len(ids),'allowed coefficients, bytes',(D/'CoefficientData25K.lean').stat().st_size)
