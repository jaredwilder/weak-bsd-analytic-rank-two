#!/bin/bash
# OM FIRE (obligation master, /solve 12-22): push whole-proof files to the live campaign box (ssh2:14146, OAI + TauCeti
# built in /root/oai/lean), fire them in parallel with `lake env lean` (never `lake build`), bring each log home to
# logs/<stem>.log, print errors + named holes + EXIT per file.  Usage: bash graph/om_fire.sh A_fullBSD_Q.lean B_fullBSD_Q.lean
set -u
cd "$(dirname "$0")/.."
K="$HOME/.ssh/oracle_vast_ed25519"; O=(-q -i "$K" -o StrictHostKeyChecking=no)
H=root@ssh6.vast.ai; P=15138; D=/root/oai/lean  # 12-22: box2 = Vast 67380529 (was ssh2:14146, destroyed 10:29 PST)
# 12-22: a loaded box (load 25 on 12 cores) reset one ssh mid-fire; scp/ssh now retry 4x, 20 s apart
retry() { for t in 1 2 3 4; do "$@" && return 0; echo "RETRY $t: $1 failed" >&2; sleep 20; done; return 1; }
O+=(-o ConnectTimeout=30 -o ServerAliveInterval=20)
# 12-22 /kbk process r1: OM21c spent a whole 5-min fire to learn `Rat.pow_den` does not exist - fire_gate already knew
# (PIN-ABSENT). Every file is gated first; a PIN-ABSENT name not in graph/om_pin_known.txt refuses that file.
# OM_SKIP_GATE=1 bypasses.
if [ "${OM_SKIP_GATE:-0}" != 1 ]; then
  for f in "$@"; do
    bad=$(PYTHONUTF8=1 python graph/fire_gate.py "$f" 2>&1 | grep -oE 'PIN-ABSENT [^ ]+' | cut -d' ' -f2 | grep -vxFf <(grep -v '^#' graph/om_pin_known.txt) || true)
    [ -n "$bad" ] && { echo "OM GATE REFUSED $f: unknown name(s): $(echo $bad)"; exit 3; }
  done
fi
# 12-22 /kbk process (/solve 3 step 3): OM28a/OM28b/OM32u each burned a 55-60 s fire on a bracket typo in a one-line
# tactic block. graph/paren_gate.py (stack match, selftest 6/6) refuses them before the push.
if [ "${OM_SKIP_GATE:-0}" != 1 ]; then PYTHONUTF8=1 python graph/paren_gate.py "$@" || { echo "OM GATE REFUSED: bracket mismatch"; exit 3; }; fi
# 12-22 /kbk process r1: 6 of 48 OM fires died on a hole applied as a function ("Function expected at ?h") and
# 25 of 48 went into the trace-match lineage nothing consumes; graph/hole_lint.py (selftest 7/7) refuses both before the push.
if [ "${OM_SKIP_GATE:-0}" != 1 ]; then PYTHONUTF8=1 python graph/hole_lint.py "$@" || { echo "OM GATE REFUSED: hole lint"; exit 4; }; fi
# 12-22 /kbk process r5 (c16e2f73): a shot importing Proofs/ZetaAndCurvePeriods sat 2 h+ behind a 9,863-module build.
# While that module has no .olean on the box, such shots route through graph/slim_fire.sh (exact .ilean closure, ~55 s
# to a verdict, statement hash checked); the slim twin imports no ZetaAndCurvePeriods, so this never recurses.
# OM_NO_SLIM=1 keeps the old path.
if [ "${OM_NO_SLIM:-0}" != 1 ]; then
  zc=()
  for f in "$@"; do grep -q '^public import OAI.NumberTheory.Transcendence.Proofs.ZetaAndCurvePeriods$' "$f" && zc+=("$f"); done
  if [ ${#zc[@]} -gt 0 ] && ! ssh "${O[@]}" -p $P $H "test -f $D/.lake/build/lib/lean/OAI/NumberTheory/Transcendence/Proofs/ZetaAndCurvePeriods.olean"; then
    echo "OM ROUTE SLIM (ZetaAndCurvePeriods.olean absent on box): ${zc[*]}"
    bash graph/slim_fire.sh "${zc[@]}"
    rest=(); for f in "$@"; do printf '%s\n' "${zc[@]}" | grep -qxF "$f" || rest+=("$f"); done
    [ ${#rest[@]} -eq 0 ] && exit 0
    set -- "${rest[@]}"
  fi
fi
T0=$(date +%s)
# 12-22 /kbk process: a live fire refreshes the hold, so graph/box_deadline.py never destroys a box in use
[ -f graph/BOX-HOLD ] && touch graph/BOX-HOLD
retry scp "${O[@]}" -P $P "$@" $H:$D/ || { echo "PUSH FAILED"; exit 2; }
names=""; for f in "$@"; do names="$names $(basename "$f")"; done
# 12-22 /kbk process: 3 of 12 fires died loading an olean a concurrent build was rewriting ("object file ... does not
# exist" / "failed to read file ... .olean.private"). A load race is not a kernel verdict: refire that file after 90 s,
# up to 3 tries; the verdict printed is the first fire that got past imports.
RACE="^[^:]*:1:0: error: (object file .* does not exist|failed to read file .*\.olean)"
retry ssh "${O[@]}" -p $P $H "cd $D; export PATH=/root/.elan/bin:\$PATH; for f in $names; do ( for t in 1 2 3; do s0=\$(date +%s); timeout 1500 nice -n 5 lake env lean \$f > \${f%.lean}.log 2>&1; rc=\$?; echo \"WALL \$((\$(date +%s)-s0)) s\" >> \${f%.lean}.log; echo \"EXIT \$rc\" >> \${f%.lean}.log; grep -qE '$RACE' \${f%.lean}.log || break; echo \"RACE try \$t: \$(grep -m1 -oE 'error: .{0,140}' \${f%.lean}.log)\" >> \${f%.lean}.race; sleep 90; done ) & done; wait"
for f in "$@"; do
  s=$(basename "${f%.lean}")
  retry scp "${O[@]}" -P $P $H:$D/$s.log logs/$s.log >/dev/null
  e=$(grep -cE ': error(\([^)]*\))?:' logs/$s.log)
  echo "== $s errors=$e $(tail -1 logs/$s.log) holes: $(grep -oE '^case [A-Za-z0-9_]+' logs/$s.log | sort -u | tr '\n' ' ')"
  grep -m1 -E ': error(\([^)]*\))?:' logs/$s.log | cut -c1-300
  # 12-22 /kbk process r1 (step 17): the verdict in one block - real (non-goal) errors with their lines, and CLOSED/NEW
  # holes against OM_BASE (a base log) when set; replaces the grep pipeline typed after ~40 fires (99 *_err.txt files)
  PYTHONUTF8=1 python graph/hole_diff.py logs/$s.log ${OM_BASE:+$OM_BASE} 2>/dev/null
done
# 12-23 /kbk process r1 (/solve 4 step 3): the hook judges the KERNEL line against the LAST file fired in the LAST
# call; a hand-picked line from an earlier fire was refused (step 2 miss 1). Print the ready line for the last file.
last=$(basename "${@: -1}"); last=${last%.lean}
kl=$(grep -a -m1 -E ': error(\([^)]*\))?:' logs/$last.log | cut -c1-200)
echo "KERNEL: ${kl:-CLEAN ($last)}" | tee logs/LAST_KERNEL.txt
