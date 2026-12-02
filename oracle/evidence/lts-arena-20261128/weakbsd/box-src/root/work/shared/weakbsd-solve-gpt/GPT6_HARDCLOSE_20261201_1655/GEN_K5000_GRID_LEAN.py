#!/usr/bin/env python3
"""Emit exact 128-cell K5000 variable-error Lean fixedpoint witnesses.
No external values trusted; decide verifies every integer condition and
original geometry; completed proof must still discharge 128 true tails,
sparse CM endpoint polynomial and full published GZK.
"""
import json
from pathlib import Path
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_HARDCLOSE_20261201_1655')
c=json.loads((D/'K5000_BLOCK_OPTIMAL_128_CANDIDATE.json').read_text())
assert len(c['original_node_indices'])==129 and len(c['cells'])==len(c['eps_int'])==128
indices=c['original_node_indices'];cells=c['cells'];eps=c['eps_int']
assert indices[0]==0 and indices[-1]==448
body='''import VariableCellSound
import GridOriginalIndex
import Mathlib
/-!
SOLVE 5000-TERM E2605 variable-tail HARD certificate, 128 adaptively
chosen original REAL grid nodes, 128 sign-correct cells. All 128
rational endpoint identities and integer strict positive TOTAL are
proved by kernel decision, NOT imported from Python.
120+ remaining real tail proofs and signed Fourier coefficient sum
must be discharged separately; GZK unformalized; no BSD claim.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessGridWitness Finset GPT6FastHarness
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5Indices : List ℕ := ['''+','.join(str(i) for i in indices)+''']
def k5Cells : List FearlessGridWitness.Cell := [
'''+',\n'.join('  ⟨'+','.join(str(v) for v in x)+'⟩' for x in cells)+''']
def k5ErrorInts : List ℤ := ['''+','.join(str(e) for e in eps)+''']

def k5Index (i:ℕ) : ℕ := k5Indices.getD (min i 128) 448
def k5Cell (i:ℕ) : FearlessGridWitness.Cell := k5Cells.getD i default
def k5ErrorInt (i:ℕ) : ℤ := k5ErrorInts.getD i 0
noncomputable def k5Node (i:ℕ) : ℝ := gridNode (k5Index i)
noncomputable def k5Lower (i:ℕ) : ℝ :=
  ((k5Cell i).d:ℝ)/(FearlessGridWitness.S:ℝ)
noncomputable def k5Epsilon (i:ℕ) : ℝ :=
  ((k5ErrorInt i:ℤ):ℝ)/(FearlessGridWitness.S:ℝ)

theorem k5Index_start : k5Index 0 = 0 := by decide
theorem k5Index_end : k5Index 128 = 448 := by decide
theorem k5Index_monotone : Monotone k5Index := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < 128
  · interval_cases i <;> decide
  · have h1 : min i 128 = 128 := Nat.min_eq_right (by omega)
    have h2 : min (i+1) 128 = 128 := Nat.min_eq_right (by omega)
    simp only [k5Index,h1,h2]
    exact le_rfl
theorem k5Node_monotone : Monotone k5Node :=
  GPT6WitnessBridge.gridNode_monotone.comp k5Index_monotone
theorem k5Node_start : k5Node 0 = 1 := by
  simpa only [k5Node,k5Index_start] using gridNode_start
theorem k5Cell_error_valid (i:ℕ) (hi:i<128) :
    validWithError (k5Cell i) (k5ErrorInt i) := by
  interval_cases i <;> decide

theorem k5Cell_original_geometry (i:ℕ) (hi:i<128) :
    (k5Cell i).a = gridInt (k5Index i) ∧
    (k5Cell i).b = gridInt (k5Index (i+1)) ∧
    (k5Cell i).l = (witnessRow (k5Index i)).l ∧
    (k5Cell i).u = (witnessRow (k5Index (i+1)-1)).u := by
  interval_cases i <;> decide
theorem k5Error_normalized (i:ℕ) :
    k5Epsilon i = ((k5ErrorInt i:ℤ):ℝ)/(FearlessGridWitness.S:ℝ) := rfl
theorem k5Cells_sum_exact :
    (∑ i ∈ Finset.range 128, (k5Cell i).d) = '''+str(c['margin_integer'])+''' := by decide
theorem k5Cells_positive :
    (0:ℤ) < ∑ i ∈ Finset.range 128, (k5Cell i).d := by
  rw [k5Cells_sum_exact]
  norm_num
theorem k5Margin_positive :
    0 < ∑ i ∈ Finset.range 128, k5Lower i := by
  have hh : (∑ i ∈ Finset.range 128, ((k5Cell i).d:ℝ)) =
      ((∑ i ∈ Finset.range 128, (k5Cell i).d):ℝ) := by
    exact_mod_cast (rfl :
      (∑ i ∈ Finset.range 128, (k5Cell i).d) =
       ∑ i ∈ Finset.range 128, (k5Cell i).d)
  simp only [k5Lower]
  rw [←Finset.sum_div, hh]
  exact div_pos (by exact_mod_cast k5Cells_positive)
    (by norm_num [FearlessGridWitness.S])
#print axioms k5Index_monotone
#print axioms k5Cell_error_valid
#print axioms k5Cell_original_geometry
#print axioms k5Cells_positive
#print axioms k5Margin_positive
end GPT6HardClose
'''
(D/'K5000Grid128.lean').write_text(body)
print('OUTPUT',len(body),'bytes','MARGIN',c['margin_real_approx'],'SOURCE',str(D/'K5000Grid128.lean'))
