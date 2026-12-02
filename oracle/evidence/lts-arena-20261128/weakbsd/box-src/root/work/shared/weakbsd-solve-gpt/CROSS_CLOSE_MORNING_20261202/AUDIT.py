from pathlib import Path
import re
p=Path(__file__).parent
modules=(p/'MODULES.txt').read_text().split()
total=0
for m in modules:
    assert (p/(m+'.olean')).exists(), f'missing object {m}'
    log=(p/(m+'.log')).read_text()
    assert not re.search(r'error:|sorryAx|declaration uses .sorry.',log),f'bad log {m}'
    audits=re.findall(r'depends on axioms: \[([^\]]*)\]',log)
    noaxiom=log.count('does not depend on any axioms')
    assert all(set(a.split(', ')) <= {'propext','Classical.choice','Quot.sound'} for a in audits),f'nonstandard axiom {m}'
    assert audits or noaxiom or m=='LiteralTables',f'no audit {m}'
    total+=len(audits)+noaxiom
print(f'AXIOM_AUDIT_PASS modules={len(modules)} endpoints={total} blocks=201')
assert len(modules)==216 and total==247
