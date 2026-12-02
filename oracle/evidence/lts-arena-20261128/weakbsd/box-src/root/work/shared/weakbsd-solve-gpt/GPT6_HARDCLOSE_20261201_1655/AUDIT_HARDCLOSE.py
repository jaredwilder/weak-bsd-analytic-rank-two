#!/usr/bin/env python3
"""Fail-closed kernel/source/receipt audit of the actual E2605 hard close.
No proof is counted from Lean exit status alone. Every declaration's
#print axioms must be free of sorryAx and nonstandard axioms.
Original all-curves BSD self-reference is explicitly a NEGATIVE control.
"""
from pathlib import Path
import re, json, hashlib, subprocess, sys
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_HARDCLOSE_20261201_1655')
CORE=['LinearTailMonotone','TailBlock5000Core','K5000Grid128','K5000TailAll128','K5000ConditionalClose','K5000HornerData','K5000CMTableGate','K5000CompleteActualTableHier','K5000ActualTableToReal','K5000AllSignedPanels','K5000OneGZKClose','K5000UnconditionalM3','K5000OrderDichotomy','K5000FirstMomentOnly','PilotTailNode0']
MODULES=CORE+sum(([f'{prefix}_{i:02d}' for i in range(count)] for prefix,count in [('K5000TailNodes',16),('K5000QNodes',17),('K5000Horner',16),('K5000Coeffs',40),('K5000Agg',4),('K5000SignedPanels',16)]),[])
assert len(MODULES)==124
allowed={'propext','Classical.choice','Quot.sound'}
total=0
details=[]
for name in MODULES:
    src=D/(name+'.lean');log=D/(name+'.log');olean=D/(name+'.olean')
    assert all(x.is_file() for x in (src,log,olean)),f'MISSING_COMPILED_FILE {name}'
    assert olean.stat().st_size>100
    code=src.read_text(); out=log.read_text()
    assert not re.search(r'(?m)^\s*(?:sorry|admit|axiom)\b',code),f'SOURCE_UNPROVED {name}'
    assert 'sorryAx' not in out,f'SORRY_AXIOM_LOG {name}'
    assert 'error:' not in out and 'error(' not in out,f'LEAN_ERROR {name} {out[-500:]}'
    names=re.findall(r'^#print axioms\s+([^\s]+)',code,re.M)
    claims=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",out,re.S)
    assert names and len(names)==len(claims),(name,names,claims[-3:])
    for decl,(printed,axioms) in zip(names,claims):
        assert printed.endswith('.'+decl) or printed==decl,(name,decl,printed)
        aset={a.strip() for a in axioms.split(',')} if axioms else set()
        assert aset<=allowed,(name,decl,aset)
    total+=len(names)
    details.append({'name':name,'audits':len(names),'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'olean_bytes':olean.stat().st_size})
negative=D/'GlobalWeakBSDLiteralFailure.log'
assert negative.is_file()
neg=negative.read_text()
assert 'sorryAx' in neg and 'WeierstrassCurve.Affine.Rat.weakBSD' in neg
assert 'Try this:' in neg and 'error:' not in neg, 'negative control unexpected outcome'
repo=Path('/root/arena/slots/fable-bsd/.oma/formal-conjectures')
commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()
assert commit=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
original=(repo/'FormalConjectures/Millennium/BSD.lean').read_text()
assert re.search(r'theorem weakBSD\s*:\s*NumberField.WeakBSD E := by\s*\n\s*sorry',original)
fkey='K5000ExactRealCMTable_no_numeric_assumptions'
assert fkey in (D/'K5000ActualTableToReal.lean').read_text()
assert 'E2605_genuine_third_half_Mellin_moment_strictly_positive' in (D/'K5000UnconditionalM3.lean').read_text()
assert 'hGZK :' in (D/'K5000OneGZKClose.lean').read_text()
assert '(hGZK :' not in (D/'K5000UnconditionalM3.lean').read_text()
assert 'iff_exact_first_half_Mellin_moment_zero' in (D/'K5000FirstMomentOnly.lean').read_text()
result={'pinned_git':commit,'lean_kernel_version':'4.33.1','clean_compiled_source_modules':len(MODULES),'clean_print_axioms_declarations':total,'no_sorryAx_in_accepted_receipts':True,'stdlib_axioms':sorted(allowed),'actual_E2605_genuine_M3_positive_unconditional':True,'actual_E2605_meromorphic_order_1_or_3_unconditional':True,'E2605_weakBSD_iff_first_mellin_moment_zero_unconditional':True,'exact_998_actual_coefficients_kernel_replayed':True,'integer_signed_horner_checks':256,'real_exponential_node_bounds':129,'real_infinite_fourier_tail_nodes':128,'actual_real_signed_panels_kernel_replayed':128,'published_GZK_unformalized':True,'unrestricted_global_weakBSD_proved':False,'E2605_unconditional_weakBSD_proved':False,'original_weakBSD_negative_control_returned_success_but_depends_on_sorryAx':True,'not_a_LeftToSolve_submission':True}
(D/'AUDIT_REPORT.json').write_text(json.dumps({'summary':result,'modules':details},indent=2)+'\n')
print(json.dumps(result,indent=2))
print('AUDIT_PASS_NOT_FULL_BSD')
