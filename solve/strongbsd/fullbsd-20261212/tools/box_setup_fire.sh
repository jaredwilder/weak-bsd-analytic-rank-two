#!/bin/bash
# One shot on a bare box: elan -> FormalConjectures @ pin -> Mathlib cache -> BSD module -> fire S1 (axioms printed).
set -euo pipefail
SHA="$1"
export PATH=/root/.elan/bin:$PATH
if ! command -v lake >/dev/null; then
  curl -sSfL -o /root/elan-init.sh https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh
  sh /root/elan-init.sh -y --default-toolchain none
fi
command -v git >/dev/null || (apt-get update -qq && apt-get install -y -qq git curl)
[ -d /root/fc ] || git clone -q https://github.com/google-deepmind/formal-conjectures /root/fc
cd /root/fc
git checkout -q "$SHA"
lake exe cache get
lake build FormalConjectures.Millennium.BSD
echo BUILD_DONE
mkdir -p FullBSD
cp /root/S1.lean FullBSD/S1.lean
printf '\n#print axioms WeierstrassCurve.Affine.fullBSD_Q\n' >> FullBSD/S1.lean
set +e
lake env lean FullBSD/S1.lean
echo "LEAN_EXIT $?"
