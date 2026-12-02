#!/usr/bin/env bash
# pull_on_return.sh : wait for the arena box (Vast 63191232) to answer again, then pull every weakBSD proof
# source + dependency home as ONE tarball. Read-only on the box (tar to stdout); writes only into $OUT.
B="C:/Users/jared/Local Sites/woocommerce-enterprise/oracle/evidence/lts-arena-20261128/box.sh"
OUT="C:/Users/jared/Local Sites/woocommerce-enterprise/oracle/evidence/lts-arena-20261128/weakbsd/solve/box-rescue"
mkdir -p "$OUT"
for i in $(seq 1 240); do
  if timeout 40 bash "$B" run "echo ALIVE" 2>/dev/null | grep -q ALIVE; then
    echo "$(date) box answered on try $i"
    timeout 1800 bash "$B" run "cd / && tar czf - --exclude='*.olean' --exclude='*.ilean' --exclude='.lake' \
      root/claude-solve root/arena/solve root/work/shared/weakbsd-solve-gpt 2>/dev/null" > "$OUT/weakbsd-src.tgz"
    echo "$(date) source tarball bytes: $(wc -c < "$OUT/weakbsd-src.tgz")"
    tar tzf "$OUT/weakbsd-src.tgz" | wc -l
    exit 0
  fi
  sleep 120
done
echo "$(date) box still down after 240 tries"
exit 1
