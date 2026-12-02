#!/usr/bin/env python3
"""All true 152 exact Tunnell ternary representation row counts.
Python integer data are merely UNTRUSTED GUESSES: every one
discharged by independent Lean kernel decide+kernel computation.
No numerical oracle or external math theorem is used.

A=2x²+y²+8z²=80755; B=2x²+y²+32z²=80755.
Use abs x,z, sign weights, exact sqrt residual.
"""
import json, hashlib, math
from pathlib import Path
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_GZK_FULLSTRIKE_20261201_1905')
data=json.loads((D/'TUNNELL_80755_CANDIDATE.json').read_text())
N=80755
for tag,c,orig in [('A',8,data['by_z_A']),('B',32,data['by_z_B'])]:
    rows={int(z):int(v) for z,v in orig}
    Z=math.isqrt(N//c)
    assert len(rows)==2*Z+1 and rows[-Z]==rows[Z]
    pos=[rows[z]*(1 if z==0 else 2) for z in range(Z+1)]
    assert sum(pos)==data[tag],(tag,sum(pos),data[tag])
    for block,start in enumerate(range(0,Z+1,8)):
        subset=list(range(start,min(start+8,Z+1)))
        s='''import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

'''
        for z in subset:
            s+=f'''
theorem tunnell_{tag}_row_{z:03d} :
    tunnellRow 80755 {c} {z} = {pos[z]} := by
  decide +kernel
#print axioms tunnell_{tag}_row_{z:03d}
'''
        s+='end GPT6GZKFullStrike\n'
        (D/f'TunnellRows_{tag}_{block:02d}.lean').write_text(s)
        print('SHARD',tag,block,'ROWS',subset,'BYTES',len(s))
    s='''import Tunnell80755Core
'''+''.join(f'import TunnellRows_{tag}_{i:02d}\n' for i in range(math.ceil((Z+1)/8)))+'''/-! Whole Tunnell ternary count by exactly kernel-verified row
counts. A naive untrusted Python integer guess cannot pass the proof.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

'''
    s+=f'def tunnell{tag}Rows : List ℕ := ['+','.join(map(str,pos))+']\n'
    s+=f'''
theorem tunnell_{tag}_all_rows (z:ℕ) (hz:z<{Z+1}) :
    tunnellRow 80755 {c} z = tunnell{tag}Rows.getD z 0 := by
  interval_cases z
'''
    for z in range(Z+1):
        s+=f'  · simpa [tunnell{tag}Rows] using tunnell_{tag}_row_{z:03d}\n'
    s+=f'''
theorem tunnell_{tag}_weighted_total :
    tunnellWeightedCount 80755 {c} = {data[tag]} := by
  unfold tunnellWeightedCount
  have hroot : Nat.sqrt (80755 / {c})+1 = {Z+1} := by decide +kernel
  rw [hroot]
  calc
    (∑ z ∈ Finset.range {Z+1}, tunnellRow 80755 {c} z) =
       ∑ z ∈ Finset.range {Z+1}, tunnell{tag}Rows.getD z 0 := by
         apply Finset.sum_congr rfl
         intro z hz
         exact tunnell_{tag}_all_rows z (Finset.mem_range.mp hz)
    _ = {data[tag]} := by decide +kernel
#print axioms tunnell_{tag}_all_rows
#print axioms tunnell_{tag}_weighted_total
end GPT6GZKFullStrike
'''
    (D/f'TunnellAll_{tag}.lean').write_text(s)
    print('ASSEMBLER',tag,'NROWS',Z+1,'TOTAL',sum(pos),'LEN',len(s))
(D/'TUNNELL_REPLAY_MANIFEST.json').write_text(json.dumps({'status':'Generated candidates require Lean kernel independently','A':{'rows':101,'total':576,'shards':13},'B':{'rows':51,'total':320,'shards':7}},indent=2)+'\n')
