#!/bin/bash
# fire_many.sh A.lean B.lean ... : upload all, compile all IN PARALLEL on the box in ONE ssh call,
# with Pre.olean (/root/fc/FullBSD) on LEAN_PATH. Prints each file's errors (first 6 lines each) + axioms.
# Box host/port read from rent2.log (KERNEL_BOX_READY line), override with BOX_HOST / BOX_PORT.
set -u
K=(-i "$HOME/.ssh/oracle_vast_ed25519" -o BatchMode=yes -o ConnectTimeout=20 -o StrictHostKeyChecking=accept-new)
LOG="$(dirname "$0")/rent2.log"
H=${BOX_HOST:-$(grep -o 'host=[^ ]*' "$LOG" | tail -1 | cut -d= -f2)}
P=${BOX_PORT:-$(grep -o 'port=[^ ]*' "$LOG" | tail -1 | cut -d= -f2)}
scp "${K[@]}" -P "$P" "$@" root@"$H":/root/fc/FullBSD/ >/dev/null 2>&1 || { echo "SCP_FAILED"; exit 2; }
names=""; for f in "$@"; do names="$names $(basename "$f")"; done
ssh "${K[@]}" -p "$P" root@"$H" "cd /root/fc && export PATH=/root/.elan/bin:\$PATH && \
  for n in $names; do sed -i 's/\r\$//' FullBSD/\$n; done && \
  for n in $names; do (timeout 500 lake env bash -c \"LEAN_PATH=\\\$LEAN_PATH:/root/fc/FullBSD lean FullBSD/\$n\" > /tmp/\$n.out 2>&1; echo \"EXIT \$n \$?\" >> /tmp/\$n.out) & done; wait; \
  for n in $names; do echo \"===== \$n\"; grep -A5 -e ': error' -e axioms -e EXIT /tmp/\$n.out | grep -v -e '^inst' -e '^hA' -e '^hM :' -e '^hent' -e '^hlim'; done" 2>&1 | grep -v -e "Welcome to vast" -e "Have fun"
