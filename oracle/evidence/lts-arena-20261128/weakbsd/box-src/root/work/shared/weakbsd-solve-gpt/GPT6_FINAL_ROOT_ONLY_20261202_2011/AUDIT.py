import pathlib,re,sys
p=pathlib.Path(sys.argv[1]); log=(p/'FinalInputAudit.replay.log').read_text()
expected=['FearlessClose2605Final.rank_exact','FearlessExplicitClose.continuation','FearlessExplicitClose.order_one_if_first_nonzero','GPT6HardClose.E2605_explicit_third_half_moment_positive','GPT6HardClose.E2605_explicit_meromorphic_order_one_or_three','GPT6CompositeGauss.actual_E2605_weakBSD_iff_raw_E32_twisted_period_zero']
actual={n:set(s.strip() for s in a.split(',') if s.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",log,re.S)}
allow={'propext','Classical.choice','Quot.sound'}
assert all(n in actual and actual[n]<=allow for n in expected),{n:actual.get(n) for n in expected}
assert not re.search('error:|sorryAx',log)
for n in expected:print('AXIOMS_CLEAN',n,sorted(actual[n]))
print('SIX_TRUE_INPUTS_KERNEL_CLEAN__GZK_PUBLISHED_UNFORMALIZED__UNIVERSAL_BSD_OPEN')
