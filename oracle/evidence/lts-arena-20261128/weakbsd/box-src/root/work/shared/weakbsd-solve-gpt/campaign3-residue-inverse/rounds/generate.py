from pathlib import Path
import json
d=Path(__file__).parent
old=json.loads((d.parent.parent/'campaign2/rounds/rounds.json').read_text())
search='first | exact? | (trace_state; fail "unclosed mathematical obligation")'
new=[]
for x in old:
    new.append(dict(step=x['step'],phase=x['phase'],route='retested in new prime-log environment: '+x['route'],proof=x['proof']))
def change(i,route,proof):
    new[i-1].update(route=route,proof=proof)
change(1,'exact prime-square law',f'''  apply Campaign3Inverse.whole_iff_prime_square.mpr
  intro E hE
  {search}''')
change(2,'construct actual meromorphic continuation and prime-square residue',f'''  intro E hE
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  {search}''')
change(3,'prime-square law via nonzero global meromorphic germ',f'''  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    {search}
  obtain ⟨L,hL⟩ := hc
  obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
  have hres := Campaign3Inverse.continued_prime_square_residue E L hL n hn
  have hr : n = (Module.finrank ℤ E.Point : ℤ) := by
    {search}
  refine ⟨L,hL,?_⟩
  rw [hn,hr]
  rfl''')
change(7,'explicit inverse and actual right-half-plane nonvanishing, then rank',f'''  intro E hE
  have hn := Campaign3Inverse.zero_free E
  obtain ⟨I,hI,hsI⟩ := Campaign3Inverse.actual_inverse_summable E
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  {search}''')
change(8,'full convergence of elliptic logarithmic prime series and arithmetic residue',f'''  intro E hE
  have hsum := Campaign3Inverse.mangoldt_summable E
  have hprime := Campaign3Inverse.mangoldt_identity E
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  {search}''')
change(9,'higher prime powers contribute zero central residue',f'''  intro E hE
  have hz := Campaign3Inverse.higher_zero_residue E
  have hd := Campaign3Inverse.prime_decomposition E
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  {search}''')
change(12,'verified modularity and prime-square comparison',f'''  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    {search}
  intro E hE
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  {search}''')
change(14,'rank recovered from exact prime-square residue and finite order',f'''  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    {search}
  obtain ⟨L,hL⟩ := hc
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  refine ⟨L,hL,?_⟩
  {search}''')
change(18,'all inverse local factors and root bounds, then arithmetic limit',f'''  intro E hE
  have hI := Campaign3Inverse.global_inverse E
  have hroot := Campaign3Inverse.elliptic_roots E
  have hbound := Campaign3Inverse.sharp_mangoldt E
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  {search}''')
change(19,'exact arithmetic dyadic count against prime-square residue',f'''  apply Campaign3Inverse.whole_iff_prime_square.mpr
  intro E hE
  have hr := Campaign2.dyadicRank_eq E
  {search}''')
change(23,'small-half-plane agreement patched, prime-square arithmetic limit',f'''  intro E hE
  have h : ∃ M : ℂ → ℂ, Meromorphic M ∧ (∀ z : ℂ, 2 < z.re → M z = E.LSeries z) := by
    {search}
  obtain ⟨M,hM,hmatch⟩ := h
  obtain ⟨L,hL,ho⟩ := Campaign2.patch_from_right E M hM hmatch
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  refine ⟨L,hL,?_⟩
  {search}''')
change(26,'first two prime-power layers after subtracting bounded remainder',f'''  intro E hE
  have hz := Campaign3Inverse.higher_uniform_bound E
  have h : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    {search}
  obtain ⟨L,hL⟩ := h
  have hmatch := Campaign3Inverse.continued_prime_square_agrees E L hL
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  refine ⟨L,hL,?_⟩
  {search}''')
change(28,'final landing of prime-square arithmetic comparison',f'''  apply Campaign3Inverse.whole_iff_prime_square.mpr
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    {search}
  obtain ⟨L,hL⟩ := hc
  refine ⟨L,hL,?_⟩
  {search}''')
change(29,'final integrated exact whole-target prime-square law',f'''  have h : Campaign3Inverse.PrimeSquareLaw := by
    intro E hE
    {search}
  exact Campaign3Inverse.whole_iff_prime_square.mpr h''')
assert len(new)==29
header='import WholePrime\nopen Complex Filter\nopen scoped Topology\nset_option maxHeartbeats 24000\nset_option maxRecDepth 1000\n'
for i,x in enumerate(new,1):
    x['round']=i
    stem=f'Round{i:02d}'
    s=header+f'namespace Campaign3Round{i:02d}\ntheorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by\n'+x['proof']+f'\n#print axioms whole_target\nend Campaign3Round{i:02d}\n'
    (d/(stem+'.lean')).write_text(s)
    x['file']=stem+'.lean'
for lo in range(1,30,7):
    txt=header
    for i in range(lo,min(lo+7,30)):
        s=(d/f'Round{i:02d}.lean').read_text(); txt+='\n'+s[s.index('namespace Campaign3Round'):]
    (d/f'Batch{lo:02d}.lean').write_text(txt)
(d/'rounds.json').write_text(json.dumps(new,indent=2))
