#!/usr/bin/env bash
# rescue_scp.sh : copy the box-side source tarball home with scp (binary-safe) and verify it
ST="$HOME/.oracle/gpt_box_arena.json"
H=$(PYTHONUNBUFFERED=1 python -c "import json,sys;print(json.load(open(sys.argv[1]))['host'])" "$ST")
P=$(PYTHONUNBUFFERED=1 python -c "import json,sys;print(json.load(open(sys.argv[1]))['port'])" "$ST")
D="C:/Users/jared/Local Sites/woocommerce-enterprise/oracle/evidence/lts-arena-20261128/weakbsd/solve/box-rescue"
mkdir -p "$D"
timeout 900 scp -i "$HOME/.ssh/oracle_vast_ed25519" -o BatchMode=yes -o ConnectTimeout=20 -P "$P" \
  "root@$H:/root/rescue/weakbsd-src.tgz" "$D/weakbsd-src.tgz"
echo "scp rc=$?"
ls -la "$D/weakbsd-src.tgz"
sha256sum "$D/weakbsd-src.tgz"
tar --force-local -tzf "$D/weakbsd-src.tgz" > "$D/listing.txt"
echo "entries: $(wc -l < "$D/listing.txt")"
for f in E41Final6.lean FamHB.lean ClaudeE34FareyChecks.lean TrueEllipticHeightNorthcott.lean AllEllipticHeightParallelogram.lean E13Base.lean; do
  echo "$f: $(grep -c "/$f\$" "$D/listing.txt")"
done
