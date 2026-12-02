import json,pathlib
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
J=json.load(open(D/'two_eps_21_K25000_candidate.json'))
old=json.load(open(D/'coarse_grid_candidate.json'))
assert len(J['cells'])==21 and sum(r[6] for r in J['cells'])==J['sum'] and J['sum']>0
assert all([a,b,l,u]==[x[0],x[1],x[4],x[5]] for (a,b,_,_,l,u,_),x in zip(J['cells'],old['cells']))
S=J['S']
for i,r in enumerate(J['cells']):
 a,b,p,n,l,u,d=r;eps=(10000*S if i==0 else S//10000)
 fp=p-n-eps
 assert (b-a)>0 and d*S*S <= (b-a)*fp*(l if fp>=0 else u),(i,'invalid witness')
print('VERIFIED_EXACT_PYTHON_21_CELLS',len(J['cells']),'sum',J['sum'])
s=['import VariableToleranceGrid','import Coarse21BSD','import Mathlib',
'/-! NEW 25,000-TERM VARIABLE-EPSILON WITNESS. All 21 literal scaled',
'integer rows were produced by untrusted Python, but EVERY integer',
'weighted-interval inequality, positivity, and original endpoint/log',
'field correspondence is now an explicit Lean decision proof.',
'Two epsilons: first panel absolute error 10000; others 1/10000.',
'No real Fourier coefficient-list equality is silently assumed. -/',
'namespace GPT6Fast25K','open GPT6Adaptive21 GPT6WitnessBridge GPT6CloseGrid',
'open FearlessGridWitness GPT6CloseRankThree',
'set_option maxHeartbeats 100000000', 'set_option maxRecDepth 20000','',
'def epsInt (i:ℕ) : ℤ := if i=0 then 10000*FearlessGridWitness.S else FearlessGridWitness.S/10000',
'','def newCells : List FearlessGridWitness.Cell := [']
for i,r in enumerate(J['cells']):
 s.append('  ⟨'+','.join(map(str,r))+'⟩'+(',' if i<20 else ''))
s.extend([']',
'def newCell (i : ℕ) : FearlessGridWitness.Cell := newCells.getD i default',
'', 'def validVariable (v : FearlessGridWitness.Cell) (eps : ℤ) : Prop :=',
'  v.a ≥ FearlessGridWitness.S ∧ v.b ≥ v.a ∧',
'  v.l ≥ 0 ∧ v.u ≥ v.l ∧',
'  v.d*FearlessGridWitness.S^2 ≤',
'    (v.b-v.a)*(v.p-v.n-eps)*',
'      (if 0 ≤ v.p-v.n-eps then v.l else v.u)',
'', 'instance (v : FearlessGridWitness.Cell) (eps : ℤ) : Decidable (validVariable v eps) := by',
'  unfold validVariable',
'  infer_instance',
'', 'theorem all_validVariable (i : ℕ) (hi : i < 21) :',
'    validVariable (newCell i) (epsInt i) := by',
'  interval_cases i <;> decide',
'', 'theorem sum_all_d_integer :',
'    (∑ i ∈ Finset.range 21, (newCell i).d) = '+str(J['sum'])+' := by decide',
'', 'theorem sum_all_d_strictly_positive :',
'    (0:ℤ) < ∑ i ∈ Finset.range 21, (newCell i).d := by',
'  rw [sum_all_d_integer]',
'  norm_num',
'', 'noncomputable def lower25k (i : ℕ) : ℝ :=',
'  ((newCell i).d:ℝ)/(FearlessGridWitness.S:ℝ)',
'', 'theorem lower25k_sum_positive :',
'    0 < ∑ i ∈ Finset.range 21, lower25k i := by',
'  have hh : (∑ i ∈ Finset.range 21, ((newCell i).d:ℝ)) =',
'    ((∑ i ∈ Finset.range 21, (newCell i).d):ℝ) := by',
'    exact_mod_cast (rfl :',
'      (∑ i ∈ Finset.range 21, (newCell i).d) =',
'      ∑ i ∈ Finset.range 21, (newCell i).d)',
'  simp only [lower25k]',
'  rw [← Finset.sum_div, hh]',
'  exact div_pos (by exact_mod_cast sum_all_d_strictly_positive)',
'    (by norm_num [FearlessGridWitness.S])',
'', 'theorem common_endpoints_and_logs (i : ℕ) (hi : i < 21) :',
'    (newCell i).a = (cell i).a ∧ (newCell i).b = (cell i).b ∧',
'    (newCell i).l = (cell i).l ∧ (newCell i).u = (cell i).u := by',
'  interval_cases i <;> decide',
'', 'theorem new_p_n_nonneg (i : ℕ) (hi : i < 21) :',
'    0 ≤ (newCell i).p ∧ 0 ≤ (newCell i).n := by',
'  interval_cases i <;> decide',
'', 'theorem epsInt_real (i : ℕ) (hi : i < 21) :',
'    ((epsInt i:ℤ):ℝ)/(FearlessGridWitness.S:ℝ) = adaptiveEps i := by',
'  by_cases h0 : i=0',
'  · subst i; norm_num [epsInt, adaptiveEps, FearlessGridWitness.S]',
'  · simp [epsInt, adaptiveEps, h0, FearlessGridWitness.S]',
'', '#print axioms all_validVariable', '#print axioms sum_all_d_strictly_positive',
'#print axioms common_endpoints_and_logs', '#print axioms epsInt_real',
'end GPT6Fast25K',''])
(D/'Adaptive25kWitness.lean').write_text('\n'.join(s))
print('GENERATED',str(D/'Adaptive25kWitness.lean'),'bytes',(D/'Adaptive25kWitness.lean').stat().st_size)
