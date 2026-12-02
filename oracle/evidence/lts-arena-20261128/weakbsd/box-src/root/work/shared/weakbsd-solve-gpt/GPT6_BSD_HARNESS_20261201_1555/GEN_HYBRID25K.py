#!/usr/bin/env python3
"""UNTRUSTED 72-cell heterogeneous 25k certificate generator.
All cells, data and geometry must be independently proved by Lean.
"""
from pathlib import Path
import json
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555')
data=json.loads((D/'HYBRID_25K_CANDIDATE.json').read_text())
rows=data['panels'];S=data['S'];total=data['margin_integer']
assert len(rows)==72 and S==10**35 and total>0
lean='''import CoarseWitness21
import GridRowsCorrespondence
import Mathlib
/-! Untrusted integer inputs for 72 true E2605 variable-tail panels:
52 original fine rows K=25000 and epsilon=10000, then 20 original
coarsened rows K=25000 and epsilon=1/10000. Every numeric row is
verified by decide. Actual Fourier/panel and GZK remain separate. -/
namespace GPT6FastHarness
open GPT6WitnessBridge GPT6Adaptive21 FearlessGridWitness Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def hybridCells : List FearlessGridWitness.Cell := [
'''+',\n'.join('  ⟨'+','.join(str(v) for v in x)+'⟩' for x in rows)+''']
theorem hybridCells_length : hybridCells.length = 72 := by decide
theorem hybridCells_valid : ∀ c ∈ hybridCells, FearlessGridWitness.valid c := by decide
def hybridCell (i:ℕ) : FearlessGridWitness.Cell := hybridCells.getD i default
def hybridIndex (i:ℕ) : ℕ := if i ≤ 52 then i else GPT6Adaptive21.idx (i-51)
noncomputable def hybridTailError (i:ℕ) : ℝ := if i<52 then 10000 else 1/10000
noncomputable def hybridNode (i:ℕ) : ℝ :=
  GPT6WitnessBridge.gridNode (hybridIndex i)
noncomputable def hybridLower (i:ℕ) : ℝ :=
  ((hybridCell i).d:ℝ)/(FearlessGridWitness.S:ℝ)
theorem hybridIndex_start : hybridIndex 0 = 0 := by decide
theorem hybridIndex_end : hybridIndex 72 = 456 := by decide
theorem hybridIndex_monotone : Monotone hybridIndex := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h1 : i < 52
  · have hh1 : i ≤ 52 := by omega
    have hh2 : i+1 ≤ 52 := by omega
    simp only [hybridIndex, if_pos hh1, if_pos hh2]
    omega
  by_cases h2 : i=52
  · subst i
    decide
  · have hi : ¬ i ≤ 52 := by omega
    have hi1 : ¬ i+1 ≤ 52 := by omega
    simp only [hybridIndex, if_neg hi, if_neg hi1]
    exact GPT6Adaptive21.idx_mono (Nat.sub_le_sub_right (Nat.le_succ i) 51)
theorem hybridNode_mono : Monotone hybridNode :=
  GPT6WitnessBridge.gridNode_monotone.comp hybridIndex_monotone
theorem hybridNode_start : hybridNode 0 = 1 := by
  simpa only [hybridNode, hybridIndex_start] using
    GPT6WitnessBridge.gridNode_start
theorem hybridCell_valid (i:ℕ) (hi:i<72) : FearlessGridWitness.valid (hybridCell i) := by
  have hh : i<hybridCells.length := by simpa [hybridCells_length] using hi
  unfold hybridCell
  rw [List.getD_eq_getElem _ _ hh]
  exact hybridCells_valid _ (List.getElem_mem hh)
theorem hybridCell_geometry (i:ℕ) (hi:i<72) :
    (hybridCell i).a = gridInt (hybridIndex i) ∧
    (hybridCell i).b = gridInt (hybridIndex (i+1)) ∧
    (hybridCell i).l = (witnessRow (hybridIndex i)).l ∧
    (hybridCell i).u = (witnessRow (hybridIndex (i+1)-1)).u := by
  interval_cases i <;> decide
theorem hybridCells_sum_exact :
    (∑ i ∈ Finset.range 72, (hybridCell i).d) = '''+str(total)+''' := by decide
theorem hybridCells_positive :
    (0:ℤ) < ∑ i ∈ Finset.range 72, (hybridCell i).d := by
  rw [hybridCells_sum_exact]
  norm_num
theorem hybridMargin_positive :
    0 < ∑ i ∈ Finset.range 72, hybridLower i := by
  have hh : (∑ i ∈ Finset.range 72, ((hybridCell i).d:ℝ)) =
      ((∑ i ∈ Finset.range 72, (hybridCell i).d):ℝ) := by
    exact_mod_cast (rfl :
      (∑ i ∈ Finset.range 72, (hybridCell i).d) =
       ∑ i ∈ Finset.range 72, (hybridCell i).d)
  simp only [hybridLower]
  rw [←Finset.sum_div, hh]
  exact div_pos (by exact_mod_cast hybridCells_positive)
    (by norm_num [FearlessGridWitness.S])
#print axioms hybridCells_valid
#print axioms hybridCell_geometry
#print axioms hybridCells_positive
#print axioms hybridMargin_positive
end GPT6FastHarness
'''
(D/'HybridGrid25K.lean').write_text(lean)
print('OUTPUT',D/'HybridGrid25K.lean','bytes',len(lean),'integer_margin',total,flush=True)
