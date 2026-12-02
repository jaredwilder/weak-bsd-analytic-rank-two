from pathlib import Path
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
source=Path('/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201/SignedOriginalPanelCore.lean').read_text()
s=source[source.index('private theorem lowerWeighted_mono'):source.index('#print axioms row_signed_real_fourier_bound_implies_actual_panel')]
s=s.replace('theorem row_signed_real_fourier_bound_implies_actual_panel','theorem row_variable_fourier_bound_implies_actual_panel')
s=s.replace('    (v : FearlessGridWitness.Cell) (hv : FearlessGridWitness.valid v)','    (v : FearlessGridWitness.Cell) (epsNum : ℤ)\n    (hv : validVariable v epsNum)')
s=s.replace('    (a : ℕ → ℤ) (T : Finset ℕ) (t0 t1 : ℝ)','    (a : ℕ → ℤ) (T : Finset ℕ) (t0 t1 eps : ℝ)\n    (hEps : ((epsNum:ℝ)/(FearlessGridWitness.S:ℝ)) = eps)')
s=s.replace('(1/10000)', '(eps)')
s=s.replace(' - 1/10000',' - eps')
s=s.replace('GPT6Strike.valid_cell_real_lower v hv', 'GPT6Fast25K.validVariable_real_lower v epsNum hv')
s=s.replace('  have hwidthEq :', '  rw [hEps] at hrecord\n  have hwidthEq :')
s=s.replace('GPT6CloseRankThree.panelLower a T t0 t1 (eps) := by','GPT6CloseRankThree.panelLower a T t0 t1 eps := by')
header='''import CellVariableSound
import SignedOriginalPanelCore
import VariableToleranceGrid
/-! True arbitrary-variable-ε real signed interval soundness. Builds
on the previous fixed epsilon geometric sign lemmas, but makes every
new 25K cell's epsilon explicit and checks its integer validity. -/
namespace GPT6Fast25K
open FearlessGridWitness GPT6CloseGrid GPT6CloseRankThree
open FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

'''
code=header+s+'\n#print axioms row_variable_fourier_bound_implies_actual_panel\nend GPT6Fast25K\n'
(D/'VariablePanelSound.lean').write_text(code)
print('GENERATED',len(code),'bytes, signature:',code[code.index('theorem row_variable_fourier'):code.index('theorem row_variable_fourier')+650])
