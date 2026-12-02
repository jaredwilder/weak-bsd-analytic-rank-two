import json,csv,pathlib
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
a={int(r['n']):int(r['an']) for r in csv.DictReader(open('/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320/E2605_coefficients_100k_nonzero.csv'))}
K=25000
pos=[(n,v) for n,v in a.items() if n<=K and v>0]
neg=[(n,-v) for n,v in a.items() if n<=K and v<0]
pos.sort();neg.sort()
def code_ws(ws):return '['+','.join(f'({v},{(ws[i+1][0]-n) if i+1<len(ws) else 0})' for i,(n,v) in enumerate(ws))+']'
assert pos[0][0]==1 and neg[0][0]==9
s=['import CoarseQBridge','/-! K=25000 truncated original elliptic E2605 signed Fourier coefficient',
'candidate list. Untrusted independent CSV suggestions, not theorems.',
'Semantic CM coefficient list correspondence is a separate open gate.',
'All 42 exact Horner p/n arithmetic receipts kernel-check these numbers.',
'No native_decide or assumed numeric facts. -/',
'namespace GPT6Fast25K','set_option maxHeartbeats 1000000000','set_option maxRecDepth 100000',
'def posHornerWeights25K : List (ℕ × ℕ) := '+code_ws(pos),
'def negHornerWeights25K : List (ℕ × ℕ) := '+code_ws(neg),
'end GPT6Fast25K','']
(D/'CMHorner25KData.lean').write_text('\n'.join(s))
q=json.load(open(D/'coarse_q_nodes.json'))
for i in range(21):
 c=[
 'import CMHorner25KData','import Adaptive25kWitness',
 f'/-! Strictly exact outward-rounded signed K25K Horner panel {i}.',
 'All supplied candidate weights are checked in Lean, not trusted. -/',
 'namespace GPT6Fast25K', 'set_option maxHeartbeats 1000000000',
 'set_option maxRecDepth 100000',
 f'theorem panel25k_{i:02}_positive :',
 f'   GPT6FixedPoint.sparseNodeLower GPT6ShortGrid.CertificateS',
 f'      {q[i+1][1]} 1 posHornerWeights25K =',
 f'     (newCell {i}).p.toNat := by decide',
 f'theorem panel25k_{i:02}_negative :',
 f'   GPT6FixedPoint.sparseNodeUpper GPT6ShortGrid.CertificateS',
 f'      {q[i][2]} 9 negHornerWeights25K =',
 f'     (newCell {i}).n.toNat := by decide',
 f'#print axioms panel25k_{i:02}_positive',
 f'#print axioms panel25k_{i:02}_negative',
 'end GPT6Fast25K','']
 (D/f'CMHorner25K_{i:02}.lean').write_text('\n'.join(c))
print('K',K,'POS NONZERO',len(pos),'NEG NONZERO',len(neg),'TOTAL',len(pos)+len(neg),'21 panel shards, 42 checks','datafile bytes',(D/'CMHorner25KData.lean').stat().st_size)
