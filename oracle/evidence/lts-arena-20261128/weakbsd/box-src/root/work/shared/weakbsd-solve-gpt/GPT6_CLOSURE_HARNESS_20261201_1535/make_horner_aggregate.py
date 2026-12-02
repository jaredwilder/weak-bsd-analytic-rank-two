import json,pathlib
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
data=json.load(open(D/'coarse_q_nodes.json'))
code=['import CoarseQBridge']+[f'import CoarseHorner_{i:02}' for i in range(21)]
code+=['/-! A true kernel audit of all 42 exact original coarse-grid Horner',
'calculations. Only the original untrusted sparse weight table remains to',
'be proved equal to the true CM coefficient function; there is no numeric',
'axiom or Python evaluator in these theorems. -/',
'namespace GPT6Adaptive21','open GPT6WitnessBridge GPT6FixedPoint GPT6ShortGrid',
'open FearlessGridWitness','set_option maxHeartbeats 100000000',
'set_option maxRecDepth 20000','']
for i in range(21):
 orig0,ql0,qhi0=data[i];orig1,ql1,qhi1=data[i+1]
 code += [f'theorem horner_{i:02} :',
 f'    sparseNodeLower CertificateS (qLo {i+1}) 1 posHornerWeights =',
 f'       (cell {i}).p.toNat ∧',
 f'    sparseNodeUpper CertificateS (qHi {i}) 9 negHornerWeights =',
 f'       (cell {i}).n.toNat := by',
 f'  have hl : qLo {i+1} = {ql1} := by decide',
 f'  have hu : qHi {i} = {qhi0} := by decide',
 f'  rw [hl,hu]',
 f'  exact ⟨GPT6ShortGrid.coarse_panel_{i:02}_positive_integer_exact,',
 f'         GPT6ShortGrid.coarse_panel_{i:02}_negative_integer_exact⟩',
 '']
code += ['theorem all_horner (i:ℕ) (hi:i<21) :',
 '   sparseNodeLower CertificateS (qLo (i+1)) 1 posHornerWeights =',
 '       (cell i).p.toNat ∧',
 '   sparseNodeUpper CertificateS (qHi i) 9 negHornerWeights =',
 '       (cell i).n.toNat := by',
 '  interval_cases i <;> first']
for i in range(21):code += [f'    | exact horner_{i:02}']
code += ['', 'theorem all_node_q (i:ℕ) (hi:i≤21) :',
 '    ((qLo i:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤',
 '       FearlessSeriesBracket.q FearlessExplicit2605.C (node i) ∧',
 '    FearlessSeriesBracket.q FearlessExplicit2605.C (node i) ≤',
 '       ((qHi i:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by',
 '  interval_cases i <;> first']
for i in range(22):code += [f'    | exact node_q_{i:02}']
code += ['', 'theorem p_n_nonneg (i:ℕ) (hi:i<21) :',
 '    0 ≤ (cell i).p ∧ 0 ≤ (cell i).n := by',
 '  interval_cases i <;> decide',
 '', '#print axioms all_horner', '#print axioms all_node_q',
 '#print axioms p_n_nonneg','end GPT6Adaptive21','']
(D/'CoarseHornerAll.lean').write_text('\n'.join(code))
print('GENERATED',len(code),'lines')
