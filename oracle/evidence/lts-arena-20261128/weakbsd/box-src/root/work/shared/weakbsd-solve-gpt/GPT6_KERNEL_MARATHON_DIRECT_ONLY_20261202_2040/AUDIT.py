import re,sys,pathlib
p=pathlib.Path(sys.argv[1]);mods='H1TailGammaProbe H1TrueOneTermTailBound ActualE2605H1ExactFourierTail ActualE2605H1FullSeriesIdentity ActualE2605H1CertifiedTruncation ActualE2605H1FiniteTail500k'.split();allowed={'propext','Classical.choice','Quot.sound'};total=0
for mod in mods:
    source=(p/(mod+'.lean')).read_text();log=(p/(mod+'.replay.log')).read_text()
    expected=re.findall(r'^#print axioms\s+(\S+)',source,re.M)
    actual=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",log,re.S)
    assert len(expected)==len(actual),(mod,len(expected),len(actual))
    for name,astring in actual:
        axioms=set(x.strip() for x in astring.split(',') if x.strip())
        assert axioms<=allowed,(mod,name,axioms)
        print('KERNEL_STANDARD_AXIOMS',name,sorted(axioms))
    assert all(any(name==n or name.endswith('.'+n) for name,_ in actual) for n in expected),mod
    total+=len(actual)
assert total==6,total
print('SIX_TRUE_E2605_H1_ANALYTIC_MODULES_STANDARD_AXIOMS__NO_H1_ZERO_OR_BSD_CLOSE')
