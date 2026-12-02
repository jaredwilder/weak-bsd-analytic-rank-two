import re,sys,pathlib
expected=dict(TriplingPolynomial=3,TriplingGroup=3,ActualTripleDescent=3,KrullKummer=5,SahRestriction=4,ResidualThree=4,ResidualCard=4,ResidualExact=4,FiniteMatrixFacts=7,ResidualScalar=1,ScalarTransport=5,ActualRestriction=4,Heegner31Residual=5,FiniteLevel=3,ResidualFiniteLevel=3)
allowed={'propext','Classical.choice','Quot.sound'}
suffix=sys.argv[1] if len(sys.argv)>1 else '.log'
total=0
for mod,count in expected.items():
    p=pathlib.Path(mod+suffix)
    t=p.read_text()
    assert not re.search(r'error:|sorryAx|declaration uses .sorry.',t),p
    xs=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",t)
    assert len(xs)==count,(mod,len(xs),count)
    for name,ax in xs:
        assert set(filter(None,(a.strip() for a in ax.split(','))))<=allowed,(name,ax)
    assert len({name for name,ax in xs})==count,mod
    total+=count
print(f'AXIOM_AUDIT_PASS modules={len(expected)} endpoints={total}')
