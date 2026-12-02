import json,pathlib
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_REAL_PANELS_20261201_1505')
J=json.load(open('/root/work/shared/weakbsd-solve-gpt/FearlessGridWitness.json'))
rows=J['rows'];assert len(rows)==617
for b in range(78):
    r=list(range(8*b,min(8*b+8,617)))
    extra=min(77,b+1)
    code=[f'import PanelLogBase',f'import RealNodePair_{b:03}',*([f'import RealNodePair_{extra:03}'] if extra!=b else []),
    f'/-! Original 617-cell real log certificate: block {b:03}, rows {r[0]}-{r[-1]}.',
    'Each row value and both true endpoint inequalities are checked by Lean.',
    'Python only generated the proof obligations; it is not trusted. -/',
    'namespace GPT6RealPanelLog',
    'open GPT6WitnessBridge FearlessGridWitness',
    'set_option maxHeartbeats 100000000',
    'set_option maxRecDepth 20000']
    for i in r:
        l=rows[i][4];u=rows[i][5]
        code += [
          f'private theorem row_l_{i:03} : (witnessRow {i}).l = {l} := by decide',
          f'private theorem row_u_{i:03} : (witnessRow {i}).u = {u} := by decide',
          f'theorem row_log_{i:03} : RowLogBounds {i} := by',
          f'  unfold RowLogBounds',
          f'  constructor',
          f'  · simpa only [row_l_{i:03}, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_{i:03}).1',
          f'  · simpa only [row_u_{i:03}, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_{i+1:03}).2.1',
          ''
        ]
    code += [f'theorem block_{b:03}_all_rows (i : ℕ)',
             f'    (hlo : {8*b} ≤ i) (hhi : i < {min(617,8*b+8)}) : RowLogBounds i := by',
             '  interval_cases i <;> first'] + [f'    | exact row_log_{i:03}' for i in r]+['',f'#print axioms block_{b:03}_all_rows','end GPT6RealPanelLog','']
    (D/f'PanelLogBlock_{b:03}.lean').write_text('\n'.join(code))
print('GENERATED',78,'blocks',sum(len(range(8*b,min(8*b+8,617))) for b in range(78)),'rows')
