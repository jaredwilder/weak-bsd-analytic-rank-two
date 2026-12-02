from pathlib import Path
import json
d=Path(__file__).parent
old=json.loads((d.parent.parent/'GPTDoctrineRounds/rounds.json').read_text())
search='first | exact? | (trace_state; fail "unclosed mathematical obligation")'
new=[
 dict(step=1,phase='IMPOSSIBLE',route='finite-correction prime-residue law',proof=f'''  apply Campaign2.whole_iff_corrected_prime_residue.mpr
  intro E hE
  {search}''')
]+[dict(step=x['step'],phase=x['phase'],route='retry with expanded certified environment: '+x['route'],proof=x['proof'].replace('first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")',search)) for x in old]
# Each replacement changes the specific mathematical route; old unreplaced
# routes are explicitly labelled retries rather than new discoveries.
def change(i,route,proof):
    new[i-1].update(route=route,proof=proof)
change(2,'torsion-free dyadic rank and sparse logarithmic residue',
f'''  apply Campaign2.whole_iff_arithmetic_residue.mpr
  intro E hE
  {search}''')
change(3,'meromorphic continuation from Re(s)>2 and exact central order',
f'''  intro E hE
  have h : ∃ M : ℂ → ℂ, Meromorphic M ∧
      (∀ z : ℂ, 2 < z.re → M z = E.LSeries z) ∧
      meromorphicOrderAt M 1 = Module.finrank ℤ E.Point := by
    {search}
  obtain ⟨M,hM,he,hr⟩ := h
  obtain ⟨L,hL,ho⟩ := Campaign2.patch_from_right E M hM he
  exact ⟨L,hL,ho.trans hr⟩''')
change(4,'signed logarithmic residue, no analytic-continuation assumption',
f'''  intro E hE
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  {search}''')
change(5,'finite meromorphic order then sparse half-unit band',
f'''  intro E hE
  apply (Campaign2.weakBSD_iff_sparse_residue_band E).mpr
  {search}''')
change(7,'Mellin model, finite correction and central rank',
f'''  intro E hE
  have h : ∃ (M : ℂ → ℂ) (S : Finset ℕ) (P Q : ℕ → ℂ → ℂ),
    Meromorphic M ∧
    (∀ i ∈ S, Differentiable ℂ (P i)) ∧ (∀ i ∈ S, Differentiable ℂ (Q i)) ∧
    (∀ i ∈ S, P i 1 ≠ 0) ∧ (∀ i ∈ S, Q i 1 ≠ 0) ∧
    (∀ z : ℂ, 3/2 < z.re → E.LSeries z =
      (∏ i ∈ S, P i z) / (∏ i ∈ S, Q i z) * M z) ∧
    meromorphicOrderAt M 1 = Module.finrank ℤ E.Point := by
    {search}
  obtain ⟨M,S,P,Q,hM,hP,hQ,hP0,hQ0,ha,hr⟩ := h
  exact Campaign2.close_corrected_model E M S P Q hM hP hQ hP0 hQ0 ha hr''')
change(8,'global meromorphic continuation and nonzero normalization, residue comparison',
f'''  intro E hE
  have h : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    {search}
  obtain ⟨L,hL⟩ := h
  obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
  apply Campaign2.close_from_log_residue E L hL n hn
  {search}''')
change(9,'local half-plane agreement patched, then rank from logarithmic limit',
f'''  intro E hE
  have h : ∃ M : ℂ → ℂ, Meromorphic M ∧ (∀ z : ℂ, 2 < z.re → M z = E.LSeries z) := by
    {search}
  obtain ⟨M,hM,hmatch⟩ := h
  obtain ⟨L,hL,ho⟩ := Campaign2.patch_from_right E M hM hmatch
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  refine ⟨L,hL,?_⟩
  {search}''')
change(12,'verified modularity followed by residue, not Taylor jet',
f'''  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    {search}
  intro E hE
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  {search}''')
change(14,'rank recovered from one nontrivial approach filter and finite order',
f'''  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    {search}
  obtain ⟨L,hL⟩ := hc
  obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
  have hr : ∃ l : Filter ℂ, l.NeBot ∧ l ≤ 𝓝[≠] (1:ℂ) ∧
      ∀ᶠ z in l, |((z-1)*logDeriv L z).re -
        (Module.finrank ℤ E.Point:ℝ)| ≤ 1/2 := by
    {search}
  obtain ⟨l,hl0,hl,hb⟩ := hr
  letI := hl0
  have he := Campaign2.residue_band_order L n (Module.finrank ℤ E.Point : ℤ)
    l hl (hL.1 1) hn (by exact_mod_cast hb)
  refine ⟨L,hL,?_⟩
  rw [hn,he]
  rfl''')
change(15,'coefficient-clearing certificate with finite Dirichlet polynomials',
f'''  intro E hE
  have h : ∃ (M : ℂ → ℂ) (B P Q : ArithmeticFunction ℂ) (SP SQ : Finset ℕ),
      (∀ n ∉ SP, P n = 0) ∧ (∀ n ∉ SQ, Q n = 0) ∧
      LSeries P 1 ≠ 0 ∧ LSeries Q 1 ≠ 0 ∧ Meromorphic M ∧
      (∀ z : ℂ, 3/2 < z.re → LSeriesSummable B z ∧ M z = LSeries B z) ∧
      ((E.LFunction : ArithmeticFunction ℂ)*Q = B*P) ∧
      meromorphicOrderAt M 1 = Module.finrank ℤ E.Point := by
    {search}
  obtain ⟨M,B,P,Q,SP,SQ,hP,hQ,hP0,hQ0,hM,hB,hclear,hr⟩ := h
  exact Campaign2.close_from_clearing_with_removable_points E M B P Q SP SQ hP hQ hP0 hQ0 hM hB hclear hr''')
change(16,'coefficient-clearing model on smaller half-plane with finite rank order',
f'''  intro E hE
  have h : ∃ (M : ℂ → ℂ) (B P Q : ArithmeticFunction ℂ) (SP SQ : Finset ℕ),
      (∀ n ∉ SP, P n = 0) ∧ (∀ n ∉ SQ, Q n = 0) ∧
      LSeries P 1 ≠ 0 ∧ LSeries Q 1 ≠ 0 ∧ Meromorphic M ∧
      (∀ z : ℂ, 2 < z.re → LSeriesSummable B z ∧ M z = LSeries B z) ∧
      ((E.LFunction : ArithmeticFunction ℂ)*Q = B*P) ∧
      meromorphicOrderAt M 1 = Module.finrank ℤ E.Point := by
    {search}
  obtain ⟨M,B,P,Q,SP,SQ,hP,hQ,hP0,hQ0,hM,hB,hclear,hr⟩ := h
  obtain ⟨L,hL,ho⟩ := Campaign2.corrected_model_right E M B P Q SP SQ hP hQ hP0 hQ0 hM hB hclear
  exact ⟨L,hL,ho.trans hr⟩''')
change(18,'Dirichlet inverse and continued logarithmic residue',
f'''  intro E hE
  obtain ⟨I,hI⟩ := Campaign2.elliptic_inverse_exists E
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    {search}
  obtain ⟨L,hL⟩ := hc
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  refine ⟨L,hL,?_⟩
  {search}''')
change(19,'finite meromorphic order and arithmetic band after explicit rank count',
f'''  intro E hE
  have hr := Campaign2.dyadicRank_eq E
  have h : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      Tendsto (fun z : ℂ ↦ (z-1)*logDeriv L z) (𝓝[≠] 1) (𝓝 (Campaign2.dyadicRank E:ℂ)) := by
    {search}
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  rw [hr] at h
  exact h''')
change(23,'direct half-unit estimate on completed modular model',
f'''  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    {search}
  intro E hE
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  apply (Campaign2.weakBSD_iff_sparse_residue_band E).mpr
  refine ⟨L,𝓝[≠] 1,inferInstance,le_rfl,hL.hasMeromorphicContinuation,?_⟩
  {search}''')
change(26,'original exact central rank with meromorphic finite order',
f'''  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    {search}
  obtain ⟨L,hL⟩ := hc
  obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
  have hr : n = (Module.finrank ℤ E.Point : ℤ) := by
    {search}
  refine ⟨L,hL,?_⟩
  rw [hn,hr]
  rfl''')
change(28,'final landing of arithmetic logarithmic rank comparison',
f'''  apply Campaign2.whole_iff_arithmetic_residue.mpr
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    {search}
  obtain ⟨L,hL⟩ := hc
  refine ⟨L,𝓝[≠] 1,inferInstance,le_rfl,hL,?_⟩
  {search}''')
change(29,'final integrated corrected prime-power residue certificate',
f'''  have h : Campaign2.CorrectedPrimeResidueLaw := by
    intro E hE
    {search}
  exact Campaign2.whole_iff_corrected_prime_residue.mpr h''')
assert len(new)==29
for i,x in enumerate(new,1):
    x['round']=i
    stem=f'Round{i:02d}'
    s='import PrimeLog\n\n/-! Campaign 2: '+str(x['step'])+' '+x['route']+'. -/\nopen Complex Filter\nopen scoped Topology\nset_option maxHeartbeats 24000\nset_option maxRecDepth 1000\n'
    s+=f'namespace Campaign2Round{i:02d}\ntheorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by\n'+x['proof']+f'\n#print axioms whole_target\nend Campaign2Round{i:02d}\n'
    (d/(stem+'.lean')).write_text(s)
    x['file']=stem+'.lean'
for lo in range(1,30,7):
    txt='import PrimeLog\n\n/-! Campaign 2 exact-target batch. -/\nopen Complex Filter\nopen scoped Topology\nset_option maxHeartbeats 24000\nset_option maxRecDepth 1000\n'
    for i in range(lo,min(lo+7,30)):
        s=(d/f'Round{i:02d}.lean').read_text(); txt+='\n'+s[s.index('namespace Campaign2Round'):]
    (d/f'Batch{lo:02d}.lean').write_text(txt)
(d/'rounds.json').write_text(json.dumps(new,indent=2))
