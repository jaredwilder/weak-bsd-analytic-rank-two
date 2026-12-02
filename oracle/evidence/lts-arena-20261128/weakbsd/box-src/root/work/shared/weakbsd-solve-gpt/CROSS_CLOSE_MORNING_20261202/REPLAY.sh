#!/usr/bin/env bash
set -euo pipefail
N=/root/work/shared/weakbsd-solve-gpt/CROSS_CLOSE_MORNING_20261202
source "$N/NUMENV.sh"
export LEAN_PATH="$N:$S/GPT62_MORNING_INDEPENDENT_20261202:$LEAN_PATH"
export N
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd "$N"; sha256sum -c SHA256.sources)
while read -r m; do
  lake env lean --root="$N" -o "$N/$m.olean" "$N/$m.lean" > "$N/$m.log" 2>&1
done < "$N/CORE_MODULES.txt"
lake env bash -c 'cat "$N/blocks.txt" | xargs -P 16 -I {} bash -c '"'"'m="$1"; lean --root="$N" -o "$N/$m.olean" "$N/$m.lean" > "$N/$m.log" 2>&1 && echo "$m PASS"'"'"' _ {}'
for m in BinnedCertificate FinalAuxClose; do
  lake env lean --root="$N" -o "$N/$m.olean" "$N/$m.lean" > "$N/$m.log" 2>&1
done
python3 "$N/AUDIT.py"
