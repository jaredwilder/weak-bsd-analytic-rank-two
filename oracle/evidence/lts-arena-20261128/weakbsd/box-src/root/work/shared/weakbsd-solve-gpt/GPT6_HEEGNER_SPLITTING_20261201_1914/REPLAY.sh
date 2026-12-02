#!/usr/bin/env bash
# Exact BSD Heegner-31 arithmetic release, no additional axioms.
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_HEEGNER_SPLITTING_20261201_1914
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
export LEAN_PATH="$D:$S/GPT6_GZK_FULLSTRIKE_20261201_1905:$BASE:$S"
echo "PINNED_GIT=$(cd "$P" && git rev-parse HEAD)"
"$B" --version
for f in Heegner31LocalSplitting Norm31LocalArithmetic Heegner31ProperEquivalence; do
  "$B" --root="$D" -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.replay.log" 2>&1 ||
    { echo "BUILD_ERROR $f"; cat "$D/$f.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$f.replay.log"; then
    echo "BAD_AXIOM_OR_COMPILER_ERROR=$f"; exit 2
  fi
  echo "CLEAN=$f"
done
echo "PEER_TRUE_HEEGNER_LEVEL_EMBEDDINGS:"
grep -F 'true_heegner_level_form_0' "$S/GPT6_GZK_FULLSTRIKE_20261201_1905/HeegnerReduced31.log"
grep -F 'true_heegner_level_form_1' "$S/GPT6_GZK_FULLSTRIKE_20261201_1905/HeegnerReduced31.log"
grep -F 'true_heegner_level_form_2' "$S/GPT6_GZK_FULLSTRIKE_20261201_1905/HeegnerReduced31.log"
if grep -Eq 'sorryAx|error:' "$S/GPT6_GZK_FULLSTRIKE_20261201_1905/HeegnerReduced31.log"; then
  echo "PEER_HEEGNER_AXIOM_REJECT"; exit 3
fi
echo "EXACT_ORIGINAL_WEAK_BSD: NOT PROVED; PROPER REDUCTION CERTIFIED ONLY"
(
 cd "$D"
 sha256sum Heegner31LocalSplitting.lean Norm31LocalArithmetic.lean Heegner31ProperEquivalence.lean REPLAY.sh > SHA256SUMS
)
sha256sum "$S/GPT6_GZK_FULLSTRIKE_20261201_1905/HeegnerReduced31.lean" "$S/GPT6_HARDCLOSE_20261201_1655/K5000UnconditionalM3.lean" "$S/GPT6_RANKONE_OBSTRUCTION_20261201_1903/TwoSelmerObstruction.lean" > "$D/PEER_SHA256SUMS"
echo "DONE: THREE CLEAN HEegner-31 MATH MODULES. GROSS-ZAGIER + BSD STILL OPEN."
