import json,pathlib,sys
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535');data=json.load(open(D/'coarse_q_nodes.json'))
qlo=[r[1] for r in data];qhi=[r[2] for r in data]
code=['import Coarse21BSD','/-! Each of 22 ORIGINAL real q endpoint brackets lifted into the',
'21-adaptive-panel certificate. All numeric rational values are',
'independently checked by the existing, compiled real_node_pair_i theorems.',
'The Python generator cannot create Lean axioms. -/',
'namespace GPT6Adaptive21','open GPT6WitnessBridge FearlessGridWitness FearlessSquarefreeAnalytic',
'set_option maxHeartbeats 100000000','set_option maxRecDepth 20000','',
'def qLowList : List ℕ := ['+','.join(map(str,qlo))+']',
'def qHighList : List ℕ := ['+','.join(map(str,qhi))+']',
'def qLo (k:ℕ) : ℕ := qLowList.getD k 0',
'def qHi (k:ℕ) : ℕ := qHighList.getD k 0',
'','theorem qS_pos : (0:ℝ)<(FearlessGridWitness.S:ℝ) := by norm_num [FearlessGridWitness.S]','']
for k,(orig,l,u) in enumerate(data[:2] if '--pilot' in sys.argv else data):
 code += [f'theorem node_q_{k:02} :',
       f'    ((qLo {k}:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤',
       f'      FearlessSeriesBracket.q FearlessExplicit2605.C (node {k}) ∧',
       f'    FearlessSeriesBracket.q FearlessExplicit2605.C (node {k}) ≤',
       f'      ((qHi {k}:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by',
       f'  have hidx : idx {k} = {orig} := by decide',
       f'  have hlo : qLo {k} = {l} := by decide',
       f'  have hhi : qHi {k} = {u} := by decide',
       f'  rw [hlo, hhi]',
       f'  change (({l}:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤',
       f'    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx {k})) ∧',
       f'    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx {k})) ≤',
       f'    (({u}:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)',
       f'  rw [hidx]',
       f'  have h := (GPT6WitnessBridge.real_node_pair_{orig:03}).2.2',
       f'  constructor',
       f'  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]',
       f'  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]',
       '',f'#print axioms node_q_{k:02}','']
code+=['end GPT6Adaptive21','']
filename='CoarseQBridgePilot.lean' if '--pilot' in sys.argv else 'CoarseQBridge.lean'
(D/filename).write_text('\n'.join(code)); print('GENERATED',filename,'lemmas',len(data[:2] if '--pilot' in sys.argv else data))
