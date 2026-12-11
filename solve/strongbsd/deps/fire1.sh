#!/bin/bash
# fire1.sh FILE.lean : upload one full-proof shot to the kernel box, compile with Pre on LEAN_PATH,
# save FILE.kernel.out beside it, print only errors (first line each) + case names + axioms.
set -u
cd "$(dirname "$0")"
K=(-i "$HOME/.ssh/oracle_vast_ed25519" -o BatchMode=yes -o ConnectTimeout=20)
H=${BOX_HOST:-$(grep -o 'host=[^ ]*' rent2.log | tail -1 | cut -d= -f2)}
P=${BOX_PORT:-$(grep -o 'port=[^ ]*' rent2.log | tail -1 | cut -d= -f2)}
H=${H:-ssh8.vast.ai}; P=${P:-32376}
f=$(basename "$1"); base="${f%.lean}"
scp "${K[@]}" -P "$P" "$f" root@"$H":/root/fc/FullBSD/ >/dev/null 2>&1 || { echo SCP_FAILED; exit 2; }
ssh "${K[@]}" -p "$P" root@"$H" "cd /root/fc && sed -i 's/\r\$//' FullBSD/$f && export PATH=/root/.elan/bin:\$PATH && \
  timeout 500 lake env bash -c 'LEAN_PATH=\$LEAN_PATH:/root/fc/FullBSD lean FullBSD/$f'" > "$base.kernel.out" 2>&1
grep -e ': error' -e '^case ' -e 'depends on axioms' "$base.kernel.out" | head -30
