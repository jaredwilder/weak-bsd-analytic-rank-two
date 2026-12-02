#!/usr/bin/env bash
set -u
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_HASSE_DISK_20261201_2004
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
export LEAN_PATH="$D:$S/FEARLESS_LOCAL_FRIcke_20261201:$S/FEARLESS_CROSSING_FALSIFICATION_20261201:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_COMPLEX_ZERO_FREE_20261201_1930:$S/gpt6-close-r2-20261201:$S/GPT6_KERNEL_STRIKE_20261201_133x:$S/GPT6_SHARP_HEAT_20261201_1727:$S/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510:$S/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:$S/GPT6_HORNER_20261201_1405:$S/GPT6_CLOSE_20261201_1312:$S/GPT6_AUDIT_20261201_1320:$S/GPT6_CAMPAIGN_20261130:/root/arena/solve/e13kern/olean:$BASE:$S/fearless-jet-build:$S/fearless-build:$S/fearless-campaign-build:$S/fearless-round3-build:$S"
for i in $(seq 1 36); do
  "$B" --root="$D" "$D/HasseProbe.lean" > "$D/HasseProbe.log" 2>&1
  rc=$?
  echo "ATTEMPT=$i RC=$rc"
  if [[ "$rc" -eq 0 ]]; then
    echo "$LEAN_PATH" > "$D/SUCCESS_LEAN_PATH"
    head -25 "$D/HasseProbe.log"
    exit 0
  fi
  missing=$(sed -n "s/.*unknown module prefix '\([^']*\)'.*/\1/p" "$D/HasseProbe.log" | head -1)
  if [[ -z "$missing" ]]; then
    echo "NO_MISSING_PREFIX: "; head -35 "$D/HasseProbe.log"; exit 1
  fi
  candidate=$(find "$S" /root/arena/solve -name "$missing.olean" -printf '%h\n' 2>/dev/null | head -1)
  if [[ -z "$candidate" ]]; then
    echo "NOT_FOUND=$missing"; exit 2
  fi
  echo "RESOLVED $missing=$candidate"
  case ":$LEAN_PATH:" in
    *":$candidate:"*) echo "LOOP_FOUND_EXISTS"; exit 3;;
    *) export LEAN_PATH="$candidate:$LEAN_PATH";;
  esac
done
echo "TOO_MANY_DEPS";exit 4
