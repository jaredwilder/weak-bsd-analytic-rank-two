import pathlib
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
def group_expr(prefix,group):return (' ++\n    ').join(f'{prefix}_{j:03}' for j in group)
for b in range(4):
 c=list(range(11*b,11*(b+1)))
 s=[*(f'import CoeffDataGroup25K_{j:03}' for j in c),
 'import PairListSemantics',
 f'/-! Hierarchical Lean proof: 25K exact coefficient LIST group aggregate',
 f'{b}/4; combines 11 independently kernel-checked coefficient groups',
 'without rerunning expensive CM integer norm-form evaluations. -/',
 'namespace GPT6CoeffCertified25K','set_option maxHeartbeats 100000000',
 'set_option maxRecDepth 100000','',
 f'def aggIndices_{b:02} : List ℕ :=\n    '+group_expr('groupIndices',c),
 f'def aggPairs_{b:02} : List (ℕ × ℤ) :=\n    '+group_expr('groupPairs',c),
 f'def aggPos_{b:02} : List (ℕ × ℕ) :=\n    '+group_expr('posPairData',c),
 f'def aggNeg_{b:02} : List (ℕ × ℕ) :=\n    '+group_expr('negPairData',c),
 '',
 f'theorem aggMapExact_{b:02} :',
 f'    (aggIndices_{b:02}.map (fun n => (n,GPT6FastE2605.fastE2605Coeff1D n))) = aggPairs_{b:02} := by',
 f'  simp only [aggIndices_{b:02}, aggPairs_{b:02}, List.map_append,',
 *(f'    groupMatches_{j:03}'+(',' if j!=c[-1] else ']') for j in c),
 '',
 f'theorem aggPosExact_{b:02} :',
 f'    GPT6CoeffTable.positivePairsOf aggPairs_{b:02} = aggPos_{b:02} := by',
 f'  simp only [aggPairs_{b:02}, aggPos_{b:02}, GPT6CoeffTable.positivePairs_append,',
 *(f'    posPairData_valid_{j:03}'+(',' if j!=c[-1] else ']') for j in c),
 '',
 f'theorem aggNegExact_{b:02} :',
 f'    GPT6CoeffTable.negativePairsOf aggPairs_{b:02} = aggNeg_{b:02} := by',
 f'  simp only [aggPairs_{b:02}, aggNeg_{b:02}, GPT6CoeffTable.negativePairs_append,',
 *(f'    negPairData_valid_{j:03}'+(',' if j!=c[-1] else ']') for j in c),
 '',
 f'#print axioms aggMapExact_{b:02}',
 f'#print axioms aggPosExact_{b:02}',
 f'#print axioms aggNegExact_{b:02}',
 'end GPT6CoeffCertified25K','']
 (D/f'CoeffGroupsAgg_{b:02}.lean').write_text('\n'.join(s))
 print('GENERATED',b,(D/f'CoeffGroupsAgg_{b:02}.lean').stat().st_size)
