#!/usr/bin/env bash
# lc_probe.sh (kbk process r1, 615217b5, 12-24): the fast kernel loop for the rank-0 lattice lemma.
# usage (from solve-strongbsd-20261221):  bash LC/lc_probe.sh LC/BODY.lean [more bodies...]
# Each BODY is wrapped by LC/lc_probe.py --build (base's imports + real-period definitions), fired with graph/probe.sh
# (all bodies in parallel), and summarised: wall seconds, error count, first errors, the axioms line.
# 12-24: the first version shelled out from Python; on this PC that `bash` was not Git Bash, nothing was fired and the
# tool printed "errors=0" for a planted wrong statement.  The verdict now comes ONLY from the log's own EXIT line:
# no EXIT line = NOT FIRED, never clean.
set -u
cd "$(dirname "$0")/.."
t0=$(date +%s)
pids=()
stems=()
for b in "$@"; do
  f=$(PYTHONUTF8=1 python LC/lc_probe.py --build "$b") || { echo "BUILD FAILED $b"; continue; }
  s=$(basename "${f%.lean}"); stems+=("$s")
  ( bash graph/probe.sh "$f" > "LC/$s.out" 2>&1 ) &
  pids+=($!)
done
for p in "${pids[@]}"; do wait "$p"; done
t1=$(date +%s)
for s in "${stems[@]}"; do
  if ! grep -aq "^EXIT" "logs/$s.log" 2>/dev/null; then echo "PROBE $s NOT FIRED (no EXIT line in logs/$s.log)"; continue; fi
  n=$(grep -ac "error" "logs/$s.log")
  echo "PROBE $s wall=$((t1-t0))s errors=$n $(grep -a '^EXIT' logs/$s.log)"
  grep -a "error" "logs/$s.log" | head -6 | cut -c1-300
  grep -a "depends on axioms\|does not depend on any axioms" "logs/$s.log" | cut -c1-300
done
