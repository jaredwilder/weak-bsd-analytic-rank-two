import pathlib, re, sys
d=pathlib.Path(__file__).parent
expected=dict(DescentCore=3,DescentRank=6,KummerCore=1,KummerFp=1,KummerLift=4,EllipticGalois=3,EllipticKummer=3,EllipticDescent=1,E2605Descent=4,DerivativeOperator=3,DerivedCocycle=5,ThreeTorsion=2,DescentControls=2)
allowed={'propext','Classical.choice','Quot.sound'}
suffix='.replay.log' if sys.argv[1:] == ['replay'] else '.log'
total=0
for mod,count in expected.items():
    t=(d/(mod+suffix)).read_text()
    assert not re.search(r'error:|sorryAx|declaration uses .sorry.',t),mod
    xs=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",t)
    assert len(xs)==count,(mod,len(xs),count)
    for n,a in xs:
        assert set(filter(None,map(str.strip,a.split(','))))<=allowed,(n,a)
    assert (d/(mod+'.olean')).exists(),mod
    total+=len(xs)
print(f'AXIOM_AUDIT_PASS modules={len(expected)} endpoints={total}')
