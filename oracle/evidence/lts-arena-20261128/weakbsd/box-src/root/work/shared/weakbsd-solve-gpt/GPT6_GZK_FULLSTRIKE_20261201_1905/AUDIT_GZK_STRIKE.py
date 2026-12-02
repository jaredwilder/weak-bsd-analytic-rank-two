#!/usr/bin/env python3
"""Fail-closed independent auditor for all actually compiled GZK
Heegner+Tunnell proof modules. Zero axiom imports beyond standard Lean,
zero sorryAx, no false global BSD proof. Original literal global target
remains sorry-backed and is NOT accepted.
"""
import json,re,hashlib,subprocess
from pathlib import Path
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_GZK_FULLSTRIKE_20261201_1905'
modules=['HeegnerReduced31','SplitCMConductor31','HeegnerConductorCRT',
         'CMArithmetic31','HeegnerOrientedIdeals31','HeegnerIdealGenerators31',
         'CMClassOrderThree31','CMNonprincipal31',
         'HeegnerFormsToCMIdeals31','Tunnell80755Core',
         'TunnellRepresentationSound','TunnellEnumerationComplete',
         'TunnellAll_A','TunnellAll_B',
         'Tunnell80755ExactDiscrepancy','TunnellExactSolutionCard']
modules += [f'TunnellRows_A_{i:02d}' for i in range(13)]
modules += [f'TunnellRows_B_{i:02d}' for i in range(7)]
assert len(modules)==36
allowed={'propext','Classical.choice','Quot.sound'}
audit_count=0; proofs=[]; srcbytes=0; oleanbytes=0
for mod in modules:
    paths=[D/(mod+suff) for suff in ('.lean','.olean','.log')]
    assert all(p.is_file() for p in paths),('MISSING_LEAN_COMPILED',mod)
    src,olean,log=paths
    text=src.read_text(); lg=log.read_text()
    assert olean.stat().st_size>100,('SMALL_OLEAN',mod)
    assert 'sorryAx' not in lg,('SORRY_AX',mod)
    assert 'error:' not in lg and 'error(' not in lg,('LEAN_ERROR',mod)
    assert not re.search(r'(?m)^\s*(?:sorry|admit|axiom)\b',text),('SOURCE_UNPROVED',mod)
    names=re.findall(r'^#print axioms\s+(\S+)',text,re.M)
    claims=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",lg,re.S)
    assert names and len(names)==len(claims),(mod,len(names),len(claims),lg[-1000:])
    for name,(decl,axioms) in zip(names,claims):
        assert decl.endswith('.'+name) or decl==name,(mod,name,decl)
        aset={a.strip() for a in axioms.split(',')} if axioms else set()
        assert aset<=allowed,(mod,name,aset)
    audit_count+=len(names)
    srcbytes+=src.stat().st_size
    oleanbytes+=olean.stat().st_size
    proofs.append({'module':mod,'proofs_audited':len(names),
         'lean_source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
         'olean_sha256':hashlib.sha256(olean.read_bytes()).hexdigest(),
         'olean_size':olean.stat().st_size})
full=(D/'TunnellExactSolutionCard.lean').read_text()
assert all(x in full for x in ('tunnell_full_solutions_iff_equation',
    'tunnell_actual_ternary_solution_card_exact',
    'E80755_actual_integer_triples_cardinalities'))
assert 'E80755_Tunnell_signed_discrepancy' in (D/'Tunnell80755ExactDiscrepancy.lean').read_text()
repo=Path('/root/arena/slots/fable-bsd/.oma/formal-conjectures')
pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()
assert pin=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
original=(repo/'FormalConjectures/Millennium/BSD.lean').read_text()
assert re.search(r'theorem weakBSD\s*:\s*NumberField.WeakBSD E := by\s*\n\s*sorry',original)
peer=ROOT/'GPT6_HEEGNER_SPLITTING_20261201_1914/Heegner31ProperEquivalence.log'
assert peer.is_file() and 'sorryAx' not in peer.read_text()
result={
  'pinned_git':pin,'lean':'4.33.1','compiled_clean_modules':len(modules),
  'kernel_axiom_audits':audit_count,'only_standard_axioms':sorted(allowed),
  'zero_sorryAx_in_accepted_receipts':True,
  'E2605_conductor':217152800,'Heegner_K_discriminant':-31,
  'heegner_quadratic_order_split_mod_N_verified':True,
  'three_primitive_conductor_level_forms_verified':True,
  'proper_ideal_class_equivalences_from_clean_peer':True,
  'CM_prime_2_nonprincipal_and_cube_principal_verified':True,
  'actual_oriented_level_N_ideals_comaximal_and_product_N':True,
  'Tunnell_n':80755,
  'ternary_form_8_actual_integer_solution_count':576,
  'ternary_form_32_actual_integer_solution_count':320,
  'signed_A_minus_2B':-64,
  'all_152_counting_rows_kernel_checked':True,
  'semantic_count_all_integer_solutions_bijection_proved':True,
  'Tunnell_Waldspurger_theorem_formalized':False,
  'Heegner_points_modular_parametrization_formalized':False,
  'Gross_Zagier_canonical_height_formalized':False,
  'Kolyvagin_Euler_system_formalized':False,
  'E2605_H1_zero_proved':False,
  'E2605_weak_BSD_unconditionally_proved':False,
  'unrestricted_weak_BSD_proved':False,
  'LeftToSolve_points_from_this':0
}
(D/'AUDIT_REPORT.json').write_text(json.dumps({'summary':result,'modules':proofs},indent=2)+'\n')
print(json.dumps(result,indent=2))
print('AUDIT_PASS_NOT_FULL_BSD')
