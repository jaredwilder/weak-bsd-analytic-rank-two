#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
cd "$P"
export PATH=/root/.elan/bin:$PATH
BASE=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$BASE:$S/GPT6_CLOSURE_HARNESS_20261201_1535:$S/GPT6_INERT_CM_SUPPORT_20261201_1655:$S/GPT6_BSD_HARNESS_20261201_1555:$S/GPT6_SHORT_GRID_20261201_1526:$S/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510:$S/GPT6_REAL_PANELS_20261201_1505:$S/GPT6_SUPPORT_20261201_1458:$S/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:$S/gpt6-close-r2-20261201:$S/GPT6_KERNEL_STRIKE_20261201_133x:$S/GPT6_HORNER_20261201_1405:$S/GPT6_CLOSE_20261201_1312:$S/GPT6_AUDIT_20261201_1320:$S/GPT6_CAMPAIGN_20261130:$S/fearless-jet-build:$S/fearless-replay-build:$S/fearless-round3-build:/root/arena/solve/e13kern/olean:$S"
exec "$@"
