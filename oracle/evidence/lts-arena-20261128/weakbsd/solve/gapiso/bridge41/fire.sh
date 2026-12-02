#!/usr/bin/env bash
# fire.sh <local .lean> [olean] : put into /root/arena/solve/b41 (or b41/olean), compile with b41/chk41.sh, show errors.
B="C:/Users/jared/Local Sites/woocommerce-enterprise/oracle/evidence/lts-arena-20261128/box.sh"
n=$(basename "$1"); b=$(basename "$1" .lean)
if [ "$2" = "olean" ]; then dst=/root/arena/solve/b41/olean/$n; else dst=/root/arena/solve/b41/$n; fi
bash "$B" put "$1" "$dst" >/dev/null
bash "$B" run "bash /root/arena/solve/b41/chk41.sh $dst $2 >/dev/null 2>&1; grep -B2 -A14 'error' /root/arena/solve/b41/$b.log | head -${3:-120}; grep -E 'depends on axioms|declaration uses|LEAN_RESULT' /root/arena/solve/b41/$b.log; sha256sum $dst"
