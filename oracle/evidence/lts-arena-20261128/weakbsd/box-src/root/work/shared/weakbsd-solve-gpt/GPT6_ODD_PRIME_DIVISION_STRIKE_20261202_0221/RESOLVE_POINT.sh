#!/usr/bin/env bash
set -u
S=/root/work/shared/weakbsd-solve-gpt; D=$S/GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
export LEAN_PATH="$D:$S/FEARLESS_JENSEN_CLOSE_20261201:$S/FEARLESS_SPECTRAL_20261201:$S/GPT62_NIGHT_ADDITION_20261202:$S/FEARLESS_GEOMETRIC_STRIKE_20261201:$S/FEARLESS_TWIST_STRIKE_20261201:$S/GPT6_GZK_FULLSTRIKE_20261201_1905:$S/GPT6_HEEGNER_SPLITTING_20261201_1914:$S/GPT6_CM_3TORSION_20261201_1929:$S/GPT6_HEEGNER_SCALE_20261201_2010:$S/GPT6_H1_HEEGNER_TRACE_STRIKE_20261201_2238:$S/GPT6_OVERNIGHT_HARDCLOSE_20261202_0127:$S/GPT6_DIRECT_GZK_BARRIER_20261201_2042:$S/GPT6_SUPPORT_20261201_1458:$S/CROSS_CLOSE_DESCENT_20261202:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_CAMPAIGN_20261130:$S/GPT6_MIRACLE_CAMPAIGN_1830:$S/fearless-round3-build:$S/fearless-build:$S/fearless-campaign-build:$S:$LEAN_PATH"
cd "$BSD_REPO"
for i in $(seq 1 36); do
  lake env lean --root="$D" -o "$D/KolyvaginPoint11And23.olean" "$D/KolyvaginPoint11And23.lean" > "$D/KolyvaginPoint11And23.log" 2>&1
  X=$?; echo "TRY=$i LEAN_EXIT=$X"
  if [[ "$X" -eq 0 ]]; then printf '%s' "$LEAN_PATH" > "$D/POINT_SUCCESS_LEAN_PATH"; cat "$D/KolyvaginPoint11And23.log"; exit 0; fi
  need=$(sed -n "s/.*unknown module prefix '\([^']*\)'.*/\1/p" "$D/KolyvaginPoint11And23.log" | head -1)
  if [[ -z "$need" ]]; then echo "MATH_PROOF_ERRORS"; sed -n '1,150p' "$D/KolyvaginPoint11And23.log"; exit 2; fi
  candidate=$(find "$S" /root/arena/solve -name "$need.olean" -printf '%h\n' 2>/dev/null | head -1)
  if [[ -z "$candidate" ]]; then echo "MISSING_NOT_FOUND=$need"; exit 3; fi
  case ":$LEAN_PATH:" in *":$candidate:"*) echo "CYCLE $need"; exit 4;; esac
  echo "RESOLVED $need=$candidate"; export LEAN_PATH="$candidate:$LEAN_PATH"
done
exit 5
