#!/usr/bin/env python3
"""Build a kernel-checked bijection between the 618 original numeric
witness node integers and the actual FearlessGridWitness.rows gridRaw.
Proven by Lean decide, not by trust in this generator.
"""
from pathlib import Path
import json
D=Path('/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201')
root=Path('/root/work/shared/weakbsd-solve-gpt')
obj=json.loads((root/'FearlessGridWitness.json').read_text())
rows=obj['rows']
nums=[r[0] for r in rows]+[rows[-1][1]]
assert len(nums)==618
quoted=',\n    '.join(str(x) for x in nums)
src=f'''import GridRowsCorrespondence
import Mathlib
/-!
SOLVE campaign: 618 exact original grid point integers, certified to be
identical to the actual 617-panel FearlessGridWitness.rows node geometry.
This is the kernel-checked data alignment needed to reuse all 1236
individual rational log³ and true exp(-C*t) endpoint proofs.
-/
namespace GPT6WitnessBridge
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

def certifiedNodeIntegers : List ℤ :=
  [{quoted}]

theorem certifiedNodeIntegers_length :
    certifiedNodeIntegers.length = 618 := by decide

theorem certifiedNodeIntegers_eq_original :
    certifiedNodeIntegers = gridRaw := by decide

theorem indexed_original_grid_point (i : ℕ) :
    gridNode i =
      ((certifiedNodeIntegers.getD i
        (certifiedNodeIntegers.getD 617 0) : ℤ):ℝ) /
            (FearlessGridWitness.S:ℝ) := by
  unfold gridNode gridInt
  rw [←certifiedNodeIntegers_eq_original]

#print axioms certifiedNodeIntegers_eq_original
#print axioms indexed_original_grid_point
end GPT6WitnessBridge
'''
p=D/'GridOriginalIndex.lean'
p.write_text(src)
print('WROTE',p,'bytes',p.stat().st_size, 'source nodes',len(nums))
