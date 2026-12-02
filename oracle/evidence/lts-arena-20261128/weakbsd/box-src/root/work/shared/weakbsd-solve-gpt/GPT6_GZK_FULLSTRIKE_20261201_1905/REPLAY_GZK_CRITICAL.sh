#!/usr/bin/env bash
# Fail-closed deterministic full arithmetic-to-Tunnell critical compilation.
# Reuses the 152 already individually kernel-proved integer row shard oleans;
# the auditor checks all 36 source, olean and transitive axiom receipts.
# A global BSD self-reference would be rejected by sorryAx.
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_GZK_FULLSTRIKE_20261201_1905
source /root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555/ENV.sh
P=/root/work/shared/weakbsd-solve-gpt/GPT6_HEEGNER_SPLITTING_20261201_1914
export LEAN_PATH="$D:$P:$LEAN_PATH"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
python3 "$D/AUDIT_GZK_STRIKE.py"
for mod in HeegnerReduced31 SplitCMConductor31 HeegnerConductorCRT CMArithmetic31 HeegnerOrientedIdeals31 HeegnerIdealGenerators31 CMClassOrderThree31 CMNonprincipal31 HeegnerFormsToCMIdeals31 Tunnell80755Core TunnellRepresentationSound TunnellEnumerationComplete TunnellAll_A TunnellAll_B Tunnell80755ExactDiscrepancy TunnellExactSolutionCard; do
  st=$(date +%s)
  lake env lean --root="$D" -o "$D/$mod.olean" "$D/$mod.lean" > "$D/$mod.replay.log" 2>&1 || {
    echo "LEAN_KERNEL_FAILED $mod"; tail -80 "$D/$mod.replay.log"; exit 1;
  }
  python3 - "$D/$mod.lean" "$D/$mod.replay.log" <<'PY'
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
  echo "CLEAN $mod SECONDS=$(( $(date +%s)-st ))"
done
python3 "$D/AUDIT_GZK_STRIKE.py"
echo 'CRITICAL_SIXTEEN_MODULE_REPLAY_SUCCESSFUL; GLOBAL_BSD_NOT_PROVED'
