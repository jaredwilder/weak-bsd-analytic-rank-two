#!/bin/bash
# Parallel kernel volley: fires every given .lean file at once against the warm project
# (the cached close module is importable), prints one LEAN_RESULT line per file.
# Usage on box: bash volley.sh f1.lean f2.lean ...
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
out=/root/arena/solve/volley_out
mkdir -p "$out"
start=$(date +%s)
for f in "$@"; do
  b=$(basename "$f" .lean)
  ( s=$(date +%s)
    timeout 900 lake env lean "$f" > "$out/$b.log" 2>&1
    rc=$?
    e=$(date +%s)
    if grep -q "error" "$out/$b.log"; then v="ERROR: $(grep -m1 'error' "$out/$b.log" | cut -c1-160)"
    elif grep -q "sorryAx" "$out/$b.log"; then v="SORRY"
    else v="CLEAN"; fi
    echo "LEAN_RESULT $b rc=$rc $((e-s))s $v" ) &
done
wait
echo "VOLLEY_SECONDS=$(( $(date +%s) - start )) files=$#"
