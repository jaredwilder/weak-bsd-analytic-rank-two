import csv,re,pathlib,json
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
a={int(r['n']):int(r['an']) for r in csv.DictReader(open('/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320/E2605_coefficients_100k_nonzero.csv'))}
prev_last=0
for b in range(44):
 src=(D/f'CoeffGroup25K_{b:03}.lean').read_text()
 ids=[int(x) for x in re.search(r'def groupIndices_'+f'{b:03}'+r' : List ℕ := \[([^\]]+)\]',src).group(1).split(',')]
 assert ids[0] >prev_last
 lo=prev_last+1
 hi=ids[-1]+1 if b<43 else 25001
 cpos=[(n,a.get(n,0)) for n in ids if a.get(n,0)>0]
 cneg=[(n,-a.get(n,0)) for n in ids if a.get(n,0)<0]
 s=[f'import CoeffGroup25K_{b:03}','import PairListSemantics',
 f'/-! Group {b:03} independent kernel-filtered data receipts, {len(ids)}',
 'actual coefficients. Pure integer arithmetic for both sign tables.',
 'The coefficient reality match is imported from groupMatches. -/',
 'namespace GPT6CoeffCertified25K',
 'set_option maxHeartbeats 100000000',
 'set_option maxRecDepth 20000',
 f'def posPairData_{b:03} : List (ℕ × ℕ) := ['+', '.join(f'({n},{v})' for n,v in cpos)+']',
 f'def negPairData_{b:03} : List (ℕ × ℕ) := ['+', '.join(f'({n},{v})' for n,v in cneg)+']',
 f'theorem posPairData_valid_{b:03} :',
 f'  GPT6CoeffTable.positivePairsOf groupPairs_{b:03} = posPairData_{b:03} := by decide',
 f'theorem negPairData_valid_{b:03} :',
 f'  GPT6CoeffTable.negativePairsOf groupPairs_{b:03} = negPairData_{b:03} := by decide',
 f'def allowedRange_{b:03} : List ℕ :=',
 f'  ((List.range {hi-lo}).map (fun n => n+{lo})).filter',
 '    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)',
 f'theorem allowedRange_exact_{b:03} : groupIndices_{b:03} = allowedRange_{b:03} := by decide',
 f'#print axioms posPairData_valid_{b:03}',
 f'#print axioms negPairData_valid_{b:03}',
 f'#print axioms allowedRange_exact_{b:03}',
 'end GPT6CoeffCertified25K','']
 (D/f'CoeffDataGroup25K_{b:03}.lean').write_text('\n'.join(s))
 prev_last=ids[-1]
assert prev_last==max(n for n in range(1,25001) if n%4==1 and n%5!=0 and n%521!=0)
print('GENERATED',44,'group data certificates, last allowable',prev_last)
