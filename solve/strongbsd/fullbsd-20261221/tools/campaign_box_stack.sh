#!/bin/bash
# Load the parent's full proof stack (openai/math @ 25d68c071b48 -> Mathlib d13f23b7 + TauCeti 3bed7e37 + OAI) onto the
# Wilder campaign box, so the strong-BSD campaigns can STATE their hard rows (E.LFunction, canonicalHeight, regulator).
# Operator 12-21: "Load the full stack". Runs on the campaign box (gpu-20261222T031744Z), never on the parent's box.
# Log: /root/oai-stack.log ; done marker: /root/oai-stack.DONE (or .FAILED)
set -u
export PATH=/root/.elan/bin:$PATH GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1
exec >> /root/oai-stack.log 2>&1
echo "== start $(date -u +%FT%TZ)"
rm -f /root/oai-stack.DONE /root/oai-stack.FAILED
fail() { echo "FAILED: $*"; date -u +%FT%TZ > /root/oai-stack.FAILED; exit 1; }

if [ ! -d /root/oai/.git ]; then
  git clone --filter=blob:none --no-checkout https://github.com/openai/math /root/oai || fail clone
  cd /root/oai && git sparse-checkout init --cone && git sparse-checkout set lean && git checkout 25d68c071b48 || fail checkout
fi
cd /root/oai/lean || fail "no lean dir"
cat lean-toolchain

# reuse the box's already-built Mathlib d13f23b7 instead of rebuilding it
mkdir -p .lake/packages
if [ ! -d .lake/packages/mathlib ]; then
  cp -a /root/proofs/.lake/packages/mathlib .lake/packages/mathlib || fail "copy mathlib"
fi
( cd .lake/packages/mathlib && git rev-parse --short HEAD )
lake exe cache get || echo "cache get skipped (oleans already present)"

# the parent's TauCeti import fix (graph/box_fix_mathlib_pin.sh), needed at this Mathlib pin
lake update -R 2>/dev/null || true
T=.lake/packages/TauCeti
for f in TauCeti/RingTheory/DedekindDomain/ValuationOfNeZero.lean TauCeti/RingTheory/DedekindDomain/SInteger/Spectrum.lean; do
  [ -f "$T/$f" ] || continue
  grep -q "Mathlib.RingTheory.RamificationInertia.Ramification" "$T/$f" && continue
  cp "$T/$f" "$T/$f.orig"
  python3 - "$T/$f" <<'PY'
import re, sys
p = sys.argv[1]; t = open(p).read().split("\n")
last = max(i for i, l in enumerate(t) if re.match(r"(public )?import ", l))
style = "public import" if t[last].startswith("public import") else "import"
t.insert(last + 1, f"{style} Mathlib.RingTheory.RamificationInertia.Ramification")
open(p, "w").write("\n".join(t))
PY
  echo "patched $f"
done

# build exactly the import cone of the whole-theorem shot
lake build \
  OAI.NumberTheory.BSD.WeakBSD \
  OAI.NumberTheory.ShaFiniteness.Comparator \
  TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated \
  TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion \
  OAI.NumberTheory.EllipticRank.Main \
  OAI.NumberTheory.RankCircuits.Analytic.HW.Radial || fail "lake build"

echo "== built $(date -u +%FT%TZ)"
date -u +%FT%TZ > /root/oai-stack.DONE
