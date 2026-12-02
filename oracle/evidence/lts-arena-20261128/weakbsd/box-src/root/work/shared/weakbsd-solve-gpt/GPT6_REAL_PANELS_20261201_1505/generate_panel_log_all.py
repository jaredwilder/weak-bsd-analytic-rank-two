import pathlib
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_REAL_PANELS_20261201_1505')
code=[f'import PanelLogBlock_{b:03}' for b in range(78)]
code+=['/-! Full 617/617 REAL original panel logarithm bounds. Every one of',
       '618 true log-node inequalities and every original witness integer',
       'entry is validated by Lean; this is not a float/trusted-data lemma. -/',
       'namespace GPT6RealPanelLog',
       'open GPT6WitnessBridge FearlessGridWitness',
       'set_option maxHeartbeats 100000000',
       'set_option maxRecDepth 20000',
       'theorem all_original_617_real_log_panels (i : ℕ) (hi : i < 617) :',
       '    RowLogBounds i := by']
for b in range(77):
    ind='  ' + '  '*b
    code += [f'{ind}by_cases h_{b:03} : i < {8*(b+1)}',
             f'{ind}· exact block_{b:03}_all_rows i (by omega) h_{b:03}',
             f'{ind}·']
code += ['  '+'  '*77+'exact block_077_all_rows i (by omega) hi',
         '#print axioms all_original_617_real_log_panels',
         'end GPT6RealPanelLog','']
(D/'PanelLogAll.lean').write_text('\n'.join(code))
print('GENERATED',str(D/'PanelLogAll.lean'),'bytes',(D/'PanelLogAll.lean').stat().st_size)
