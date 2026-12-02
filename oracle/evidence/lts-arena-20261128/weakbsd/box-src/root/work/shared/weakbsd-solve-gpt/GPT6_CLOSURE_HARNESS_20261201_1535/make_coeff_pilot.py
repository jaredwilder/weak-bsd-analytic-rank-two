import csv,pathlib,json
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
a={int(r['n']):int(r['an']) for r in csv.DictReader(open('/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320/E2605_coefficients_100k_nonzero.csv'))}
ids=[1,9,13,17,29,37,41,49,53,61,73,1009,5001,9997,10001,30001,49993,70001,99997]
s=['import E2605FastOneDimAllCoefficients','/-! Pilot exact checker. Every expected coefficient is an untrusted CSV suggestion,', 'and independently checked by Lean `decide +kernel` against explicit one-dimensional', 'CM lattice arithmetic. No `native_decide`, no admitted data, no external axiom. -/', 'namespace GPT6CoeffAudit','set_option maxHeartbeats 0','set_option maxRecDepth 20000']
for n in ids:
 v=a.get(n,0)
 s += [f'theorem coeff_{n} : GPT6FastE2605.fastE2605Coeff1D {n} = ({v}:ℤ) := by decide +kernel',f'#print axioms coeff_{n}']
s += ['end GPT6CoeffAudit','']
(D/'CoefficientPilot.lean').write_text('\n'.join(s))
print('ids',list(zip(ids,[a.get(n,0) for n in ids])))
