from pathlib import Path
import json
d=Path(__file__).parent
R='OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1'
R4='OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4'
A='GPTConsolidatedAnalytic'
F='GPTConsolidatedFinal'
C='GPTConsolidated'
D='GPTConsolidatedDirect'
Q='GPTConsolidatedEquiv'
G='GPTWeakBSD'
common = '''import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
'''
search='first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")'
allsearch='  all_goals '+search
S=[]
def add(step,phase,route,proof,refs):
    S.append(dict(step=step,phase=phase,route=route,proof=proof,refs=refs))
add(2,'THINK BIGGER','direct torsion-free finite descent',
f'''  apply ({D}.whole_iff_direct_descent_law).mpr
  intro E hE
  {search}''',[D+'.whole_iff_direct_descent_law',D+'.finite_generation_all'])
add(3,'JSPACE','finite-index independent basis',
f'''  intro E hE
  have hc : ∃ (L : ℂ → ℂ) (r : ℕ) (v : Fin r → E.Point),
      HasseWeil.HasAnalyticContinuation E L ∧ LinearIndependent ℤ v ∧
      Finite (E.Point ⧸ Submodule.span ℤ (Set.range v)) ∧ analyticOrderAt L 1 = r := by
    {search}
  obtain ⟨L,r,v,hL,hv,hf,ha⟩ := hc
  exact {C}.finite_index_taylor_certificate E L hL r v hv hf ha''',[C+'.finite_index_basis_rank',C+'.finite_index_taylor_certificate',C+'.finite_rank_zero',C+'.finite_cyclic_quotient_rank',C+'.nontorsion_of_finrank_ne_zero',C+'.no_large_prime_torsion'])
add(4,'THINK BIGGER','R4 continuation and rank',
f'''  apply {R4}.main {D}.finite_generation_all
{allsearch}''',[D+'.finite_generation_all',F+'.absolute_convergence_all'])
add(5,'JSPACE','exact Selmer growth and stationary Sha',
f'''  apply {R}.main {D}.finite_generation_all
{allsearch}''',[C+'.growth_rank_le',C+'.growth_rank_eq_iff_stabilization',C+'.rank_eq_of_shifted_dyadic_test',C+'.dyadic_test_of_bounded',C+'.torsion_card_mono_succ'])
add(6,'THINK BIGGER','finite-level dyadic alternative',
f'''  apply {C}.whole_from_dyadic_test {D}.finite_generation_all
{allsearch}''',[C+'.whole_from_dyadic_test',C+'.sha_growth_lower'])
add(7,'KBK 1/3','instrument: two-sided growth',
f'''  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a C₀ D₀ N : ℕ),
      HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = a ∧
      (∀ n ≥ N, 2^(Module.finrank ℤ E.Point*n) ≤ C₀*2^(a*n)) ∧
      (∀ n ≥ N, 2^(a*n) ≤ D₀*2^(Module.finrank ℤ E.Point*n)) := by
    {search}
  obtain ⟨L,a,C₀,D₀,N,hL,ha,h1,h2⟩ := h
  have he := {C}.exponent_eq_of_comparable_growth h1 h2
  exact ⟨L,hL,ha.trans (by rw [he])⟩''',[C+'.exponent_le_of_eventual_domination',C+'.exponent_eq_of_comparable_growth'])
add(7,'KBK 2/3','parity-squeezed Taylor jet',
f'''  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasAnalyticContinuation E L ∧
      analyticOrderAt L 1 = a ∧ Module.finrank ℤ E.Point % 2 = a % 2 ∧
      Module.finrank ℤ E.Point ≤ a+1 ∧ a ≤ Module.finrank ℤ E.Point+1 := by
    {search}
  obtain ⟨L,a,hL,ha,hp,hl,hu⟩ := h
  exact {C}.rank_from_parity_jet E L hL a ha hp hl hu''',[C+'.parity_squeeze',C+'.rank_from_parity_jet',C+'.no_parity_only_upper_bound'])
add(7,'KBK 3/3','parity amplifies growth to four',
f'''  apply {C}.whole_from_parity_four_test {D}.finite_generation_all
{allsearch}''',[C+'.whole_from_parity_four_test','GPTConsolidatedParity.rank_eq_from_parity_growth','GPTConsolidatedParity.one_dimensional_growth_passes','GPTConsolidatedParity.two_dimensional_growth_fails'])
add(8,'THINK BIGGER','first-layer Sha certificate',
f'''  apply {C}.whole_from_small_sha_two {D}.finite_generation_all
{allsearch}''',[C+'.whole_from_small_sha_two','GPTConsolidatedTorsion.layer_card_bound','GPTConsolidatedTorsion.small_first_layer_four_test'])
add(9,'JSPACE','reversibility of Selmer comparison',
f'''  have h3 : {R}.H3 := by
    {search}
  apply ({Q}.weakBSD_iff_stabilization {D}.finite_generation_all h3).mpr
  {search}''',[Q+'.weakBSD_iff_stabilization',Q+'.stabilization_from_weakBSD','GPTConsolidatedFinite.finite_no_infinite_two_divisible','GPTConsolidatedFinite.tower_layer_order'])
add(10,'THINK BIGGER','modularity and central rank after audited convergence',
f'''  apply {F}.whole_from_modularity_rank
{allsearch}''',[F+'.absolute_convergence_all',F+'.whole_from_modularity_rank',A+'.continuation_of_modularity'])
add(11,'IMPOSSIBLE','strong BSD route, audit all dependencies',
f'''  intro E hE
  have hs : WeierstrassCurve.Affine.NumberField.StrongBSD E := by
    {search}
  exact hs.weakBSD''',[G+'.no_pointwise_completion_of_dirichlet',G+'.inverse_completion_entire',Q+'.weakBSD_iff_stabilization'])
add(12,'THINK BIGGER','central Taylor jet',
f'''  intro E hE
  have hj : ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L ∧
      (∀ j : ℕ, j < Module.finrank ℤ E.Point → iteratedDeriv j L 1 = 0) ∧
      iteratedDeriv (Module.finrank ℤ E.Point) L 1 ≠ 0 := by
    {search}
  obtain ⟨L,hL,hl,hn⟩ := hj
  exact {G}.close_from_jet E L hL hl hn''',[G+'.close_from_jet'])
add(13,'KBK 1/3','continuation separated from central vanishing',
f'''  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L := by
    {search}
  obtain ⟨L,hL⟩ := hc
  apply {G}.close_from_jet E L hL
{allsearch}''',[F+'.continuation_from_matching_forms',G+'.close_from_jet'])
add(13,'KBK 2/3','direct central order via modular forms',
f'''  have hm : {A}.ModularityBridge := by
    {search}
  intro E hE
  obtain ⟨L,hL⟩ := {F}.continuation_from_matching_forms hm E
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  have hr : analyticOrderAt L 1 = Module.finrank ℤ E.Point := by
    {search}
  rw [(hL.1 1).meromorphicOrderAt_eq,hr]
  rfl''',[A+'.hecke_eq_dirichlet_of_two_lt',A+'.eq_LSeries_of_summable',F+'.continuation_from_matching_forms'])
add(13,'KBK 3/3','direct one-level descent with finite generation',
f'''  intro E hE
  haveI := {D}.finite_generation_all E
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ {D}.freeDescent E.Point 2 = 2^a := by
    {search}
  obtain ⟨L,a,hL,ha,hd⟩ := h
  exact {D}.weakBSD_of_direct_descent E L hL a ha hd''',[D+'.free_descent_card',D+'.weakBSD_of_direct_descent'])
add(14,'THINK BIGGER','meromorphic comparison independent of choice',
f'''  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    {search}
  obtain ⟨L,hL⟩ := hc
  refine ⟨L,hL,?_⟩
  {search}''',[D+'.weakBSD_iff_direct_descent',Q+'.stabilization_from_weakBSD'])
add(15,'JSPACE','analytic order finite; then arithmetic comparison',
f'''  intro E hE
  have hc : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a := by
    {search}
  obtain ⟨L,a,hL,ha⟩ := hc
  haveI := {D}.finite_generation_all E
  have h : {D}.freeDescent E.Point 2 = 2^a := by
    {search}
  exact {D}.weakBSD_of_direct_descent E L hL a ha h''',[F+'.absolute_convergence_all',D+'.weakBSD_iff_direct_descent',G+'.inverse_completion_recover_regular',G+'.no_strong_fe_pair_pointwise'])
add(16,'THINK BIGGER','rank lower and upper inequalities',
f'''  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ Module.finrank ℤ E.Point ≤ a ∧
      a ≤ Module.finrank ℤ E.Point := by
    {search}
  obtain ⟨L,a,hL,ha,h1,h2⟩ := h
  exact ⟨L,hL,ha.trans (by rw [le_antisymm h1 h2])⟩''',[C+'.growth_rank_le',C+'.finite_index_basis_rank'])
add(17,'JSPACE','central germ, regularized Gamma and rank',
f'''  intro E hE
  have h : ∃ (Λ U : ℂ → ℂ), HasseWeil.HasAnalyticContinuation E (U * Λ) ∧
      AnalyticAt ℂ Λ 1 ∧ AnalyticAt ℂ U 1 ∧ U 1 ≠ 0 ∧
      analyticOrderAt Λ 1 = Module.finrank ℤ E.Point := by
    {search}
  obtain ⟨Λ,U,hL,hΛ,hU,hu,hr⟩ := h
  refine ⟨U*Λ,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq,analyticOrderAt_mul hU hΛ,
    hU.analyticOrderAt_eq_zero.mpr hu,zero_add,hr]
  rfl''',[G+'.inverse_completion_entire',G+'.inverse_completion_recover_regular',G+'.pointwise_completion_forces_zero_nat',G+'.no_pointwise_completion_of_dirichlet'])
add(18,'THINK BIGGER','rank zero/one/high split without Sha',
f'''  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a := by
    {search}
  obtain ⟨L,a,hL,ha⟩ := h
  have hr : Module.finrank ℤ E.Point = a := by
    by_cases h0 : a = 0
    · subst a
      {search}
    · by_cases h1 : a = 1
      · subst a
        {search}
      · have hh : 2 ≤ a := by omega
        {search}
  exact ⟨L,hL,ha.trans (by rw [hr])⟩''',[D+'.finite_generation_all',F+'.absolute_convergence_all'])
add(19,'KBK 1/5','complete direct route using matching forms',
f'''  apply {A}.whole_from_modularity_and_rank {F}.absolute_convergence_all
{allsearch}''',[A+'.whole_from_modularity_and_rank',F+'.absolute_convergence_all'])
add(19,'KBK 2/5','arithmetic rank certificate from finite span quotient',
f'''  intro E hE
  have h : ∃ (L : ℂ → ℂ) (r : ℕ) (v : Fin r → E.Point),
      HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = r ∧
      LinearIndependent ℤ v ∧ Finite (E.Point ⧸ Submodule.span ℤ (Set.range v)) := by
    {search}
  obtain ⟨L,r,v,hL,ha,hv,hf⟩ := h
  exact ⟨L,hL,ha.trans (by rw [{C}.finite_index_basis_rank E.Point r v hv hf])⟩''',[C+'.finite_index_basis_rank',C+'.finite_quotient_rank_span'])
add(19,'KBK 3/5','parity + two bounds, meromorphic version',
f'''  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ Module.finrank ℤ E.Point % 2 = a % 2 ∧
      Module.finrank ℤ E.Point ≤ a+1 ∧ a ≤ Module.finrank ℤ E.Point+1 := by
    {search}
  obtain ⟨L,a,hL,ha,hp,h1,h2⟩ := h
  have he := {C}.parity_squeeze hp h1 h2
  exact ⟨L,hL,ha.trans (by rw [he])⟩''',[C+'.parity_squeeze',C+'.no_parity_only_upper_bound'])
add(19,'KBK 4/5','compare at one finite-level descent count',
f'''  intro E hE
  haveI := {D}.finite_generation_all E
  have h : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
    {search}
  exact h''',[D+'.whole_iff_direct_descent_law',D+'.free_descent_card'])
add(19,'KBK 5/5','joint modularity and direct descent',
f'''  have hm : {A}.ModularityBridge := by
    {search}
  intro E hE
  haveI := {D}.finite_generation_all E
  obtain ⟨L,hL⟩ := {F}.continuation_from_matching_forms hm E
  have h : ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧ {D}.freeDescent E.Point 2 = 2^a := by
    {search}
  obtain ⟨a,ha,hd⟩ := h
  exact {D}.weakBSD_of_direct_descent E L hL.hasMeromorphicContinuation a ha hd''',[F+'.continuation_from_matching_forms',D+'.weakBSD_of_direct_descent'])
add(20,'THINK BIGGER','direct vanishing and nonvanishing split',
f'''  have hm : {A}.ModularityBridge := by
    {search}
  intro E hE
  obtain ⟨L,hL⟩ := {F}.continuation_from_matching_forms hm E
  apply {G}.close_from_jet E L hL
{allsearch}''',[F+'.absolute_convergence_all',G+'.close_from_jet'])
add(21,'WINNER','final exact target, audited strongest direct route',
f'''  have hm : {A}.ModularityBridge := by
    {search}
  have hr : {A}.CentralRankLaw := by
    {search}
  exact {F}.whole_from_modularity_rank hm hr''',[D+'.finite_generation_all',F+'.absolute_convergence_all',F+'.whole_from_modularity_rank',D+'.whole_iff_direct_descent_law'])
assert len(S)==28,len(S)
for i,x in enumerate(S,2):
    stem=f'Round{i:02d}'
    txt=common+f'/-! SOLVE step {x["step"]}, {x["phase"]}: {x["route"]}. -/\n'
    txt+='\n'.join('#print axioms '+q for q in x['refs'])+'\n'
    txt+='namespace GPTDoctrineRound\n'
    txt+='theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by\n'
    txt+=x['proof']+'\n#print axioms whole_target\nend GPTDoctrineRound\n'
    (d/(stem+'.lean')).write_text(txt)
    x['file']=stem+'.lean'
    x['round']=i
(d/'rounds.json').write_text(json.dumps(S,indent=2))
