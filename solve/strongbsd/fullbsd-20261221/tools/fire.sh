#!/bin/bash
# fire K whole-proof files in parallel: fire.sh A.lean B.lean ...
export PATH=/root/.elan/bin:$PATH GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1
cd /root/oai/lean
for f in "$@"; do ( timeout 1500 lake env lean "$f" > "${f%.lean}.log" 2>&1; echo "EXIT $?" >> "${f%.lean}.log" ) & done; wait
for f in "$@"; do l="${f%.lean}.log"; echo "== $f errors=$(grep -c ': error' $l) $(tail -1 $l)"; grep -m1 ': error' -A3 $l; done
