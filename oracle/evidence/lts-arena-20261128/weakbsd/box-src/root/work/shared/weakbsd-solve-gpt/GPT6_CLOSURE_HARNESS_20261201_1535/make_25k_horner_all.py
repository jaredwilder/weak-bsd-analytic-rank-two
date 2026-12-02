import json,pathlib
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
q=json.load(open(D/'coarse_q_nodes.json'))
s=['import CoarseHornerAll','import CMHorner25KData','import Adaptive25kWitness']+[f'import CMHorner25K_{i:02}' for i in range(21)]
s+=['/-! Fully kernel checked aggregate for 42 exact signed Horner results',
'at K25000, reusing 22 true real original q endpoints.',
'The coefficient table identity is a SEPARATE open proof obligation. -/',
'namespace GPT6Fast25K',
'open GPT6Adaptive21 GPT6FixedPoint',
'set_option maxHeartbeats 100000000',
'set_option maxRecDepth 100000','']
for i in range(21):
 s += [f'theorem horner25_{i:02} :',
 f'  sparseNodeLower CertificateS25K (qLo {i+1}) 1 posHornerWeights25K = (newCell {i}).p.toNat ∧',
 f'  sparseNodeUpper CertificateS25K (qHi {i}) 9 negHornerWeights25K = (newCell {i}).n.toNat := by',
 f'  have hL : qLo {i+1} = {q[i+1][1]} := by decide',
 f'  have hU : qHi {i} = {q[i][2]} := by decide',
 f'  rw [hL,hU]',
 f'  exact ⟨panel25k_{i:02}_positive, panel25k_{i:02}_negative⟩',
 '']
s += ['theorem all_horner25 (i : ℕ) (hi : i < 21) :',
 '  sparseNodeLower CertificateS25K (qLo (i+1)) 1 posHornerWeights25K = (newCell i).p.toNat ∧',
 '  sparseNodeUpper CertificateS25K (qHi i) 9 negHornerWeights25K = (newCell i).n.toNat := by',
 '  interval_cases i']
s += [f'  · exact horner25_{i:02}' for i in range(21)]
s += ['', '#print axioms all_horner25','end GPT6Fast25K','']
(D/'Horner25KAll.lean').write_text('\n'.join(s))
print('GENERATED',len(s),'lines')
