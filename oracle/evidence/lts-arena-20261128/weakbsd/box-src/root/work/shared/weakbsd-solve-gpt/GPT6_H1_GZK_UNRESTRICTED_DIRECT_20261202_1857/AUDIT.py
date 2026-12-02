import re,sys,pathlib
p=pathlib.Path(sys.argv[1])
mods='ActualK71ThreeTorsionEigenBasis ActualK71ExactEigenlines ActualK71ExactEigenlineCard ActualKummerFrobeniusCosetRigidity ActualAffinePrimeLiftFixedField ActualUnconditionalPrimeLiftDetector ActualSelectedFrobScalarAllLifts ActualInverseFrobeniusAllLifts ActualUnconditionalBothFrobSigns'.split()
allowed={'propext','Classical.choice','Quot.sound'}
total=0
for mod in mods:
    source=(p/(mod+'.lean')).read_text(); log=(p/(mod+'.replay.log')).read_text()
    expected=re.findall(r'^#print axioms\s+(\S+)',source,re.M)
    actual=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",log,re.S)
    assert len(expected)==len(actual),(mod,len(expected),len(actual))
    for name,astring in actual:
        axioms=set(x.strip() for x in astring.split(',') if x.strip())
        assert axioms<=allowed,(mod,name,axioms)
        print(name,':',astring.replace('\n',' '))
    assert all(any(name==n or name.endswith('.'+n) for name,_ in actual) for n in expected),mod
    total+=len(actual)
assert total==16,total
print('9_NEW_MODULES_16_AXIOM_AUDITS_KERNEL_PASS__H1_AND_BSD_OPEN')
