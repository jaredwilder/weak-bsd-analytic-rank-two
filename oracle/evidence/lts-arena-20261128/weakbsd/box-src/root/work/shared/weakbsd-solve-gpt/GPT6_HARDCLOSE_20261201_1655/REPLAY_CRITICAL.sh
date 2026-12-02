#!/usr/bin/env bash
# Focused transitive kernel recompile of all critical final theorems.
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_HARDCLOSE_20261201_1655
source /root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555/ENV.sh
export LEAN_PATH="$D:/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535:$LEAN_PATH"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
for mod in K5000CompleteActualTableHier K5000ActualTableToReal K5000AllSignedPanels K5000OneGZKClose K5000UnconditionalM3 K5000OrderDichotomy K5000FirstMomentOnly; do
  echo "BEGIN $mod"
  lake env lean --root="$D" -o "$D/$mod.olean" "$D/$mod.lean" > "$D/$mod.critical.log" 2>&1 || {
    echo "LEAN_FAILED $mod"; tail -65 "$D/$mod.critical.log"; exit 1;
  }
  python3 - "$D/$mod.lean" "$D/$mod.critical.log" <<'PY'
import re,sys
source=open(sys.argv[1]).read()
log=open(sys.argv[2]).read()
assert 'error:' not in log and 'sorryAx' not in log
names=re.findall(r'^#print axioms\s+(\S+)',source,re.M)
claims=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",log,re.S)
assert len(names)==len(claims) and names
for name,(decl,axioms) in zip(names,claims):
 assert decl.endswith('.'+name) or decl==name
 assert set(map(str.strip,filter(None,axioms.split(',')))) <= {'Classical.choice','Quot.sound','propext'}
print('STANDARD_AXIOMS_ONLY',len(names),'DECLARATIONS')
PY
  echo "CLEAN $mod"
done
python3 "$D/AUDIT_HARDCLOSE.py"
echo 'CRITICAL_SEVEN_KERNEL_REPLAY_SUCCESSFUL; GLOBAL_BSD_NOT_PROVED'
