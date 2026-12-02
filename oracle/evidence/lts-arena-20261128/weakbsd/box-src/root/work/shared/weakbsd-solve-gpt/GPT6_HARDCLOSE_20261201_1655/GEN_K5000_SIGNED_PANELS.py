#!/usr/bin/env python3
"""The actual 128 signed polynomial inequalities follow by a single
generic Lean theorem and 128 X genuine original q + positive/negative
integer Horner receipts, conditional only on ONE full K5000 CM TABLE
identity. This generator never admits the table: it remains explicit.
"""
from pathlib import Path
import json
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_HARDCLOSE_20261201_1655')
c=json.loads((D/'K5000_BLOCK_OPTIMAL_128_CANDIDATE.json').read_text())
dall=json.loads((D/'K5000_BLOCK_448_CANDIDATE.json').read_text())
qnodes=json.loads((D/'K5000_QNODES_MANIFEST.json').read_text())['q_lohi']
idx=c['original_node_indices']
assert len(qnodes)==129 and len(idx)==129
for block in range(16):
    s=f'''import K5000CMTableGate
import K5000Horner_{block:02d}
import K5000QNodes_{block:02d}
import K5000QNodes_{block+1:02d}
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

'''
    for j in range(block*8,(block+1)*8):
        q0lo,q0hi=qnodes[j]
        q1lo,q1hi=qnodes[j+1]
        s+=f'''
theorem k5_actual_signed_panel_{j:03d}
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell {j}).p-(k5Cell {j}).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node ({j}+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node {j}))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable {j} (by decide)
    {q0lo} {q0hi} {q1lo} {q1hi}
  · rw [hScale]
    exact (k5_real_q_node_{j:03d}).1
  · rw [hScale]
    exact (k5_real_q_node_{j:03d}).2
  · rw [hScale]
    exact (k5_real_q_node_{j+1:03d}).1
  · rw [hScale]
    exact (k5_real_q_node_{j+1:03d}).2
  · exact k5_panel_{j:03d}_pos_exact
  · exact k5_panel_{j:03d}_neg_exact

#print axioms k5_actual_signed_panel_{j:03d}
'''
    s+='end GPT6HardClose\n'
    (D/f'K5000SignedPanels_{block:02d}.lean').write_text(s)
    print('SHARD',block,'EIGHT PANELS',(block*8,(block+1)*8-1),'SOURCE BYTES',len(s),flush=True)
# all signed aggregation
s='import K5000ConditionalClose\n'+''.join(f'import K5000SignedPanels_{i:02d}\n' for i in range(16))
s+='''/-! EXACT ALL 128 signed original E2605 5000-coeff panels, given
the ONE true coefficient-table identity. The real infinite tail,
real logarithm values, far Mellin integral and positive 128-cell
grid are already fully kernel-proved. No GZK assumed in numeric layer.
-/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem k5_all_actual_signed_panels_of_exact_table
    (hTable : ExactK5000CMCoefficientTable) :
    ∀ i<128,
      (((k5Cell i).p-(k5Cell i).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (i+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node i))^n) := by
  intro i hi
  interval_cases i
'''
for j in range(128):
    s+=f'  · exact k5_actual_signed_panel_{j:03d} hTable\n'
s+='''
theorem E2605_weakBSD_of_exact_5000_CM_table_and_published_GZK
    (hGZK : GPT6CloseRankThree.PublishedGZK2605)
    (hTable : ExactK5000CMCoefficientTable) :
    WeierstrassCurve.Affine.NumberField.WeakBSD
      (FearlessSquarefreeAnalytic.W 2605).toAffine := by
  exact E2605_weakBSD_of_128_5000_true_CM_panels_and_GZK
    hGZK (k5_all_actual_signed_panels_of_exact_table hTable)

#print axioms k5_all_actual_signed_panels_of_exact_table
#print axioms E2605_weakBSD_of_exact_5000_CM_table_and_published_GZK
end GPT6HardClose
'''
(D/'K5000AllSignedPanels.lean').write_text(s)
