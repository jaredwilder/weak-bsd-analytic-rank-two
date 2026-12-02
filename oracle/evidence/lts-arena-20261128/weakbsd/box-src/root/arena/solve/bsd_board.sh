#!/bin/bash
# BSD close board: every WeakBSD-concluding theorem on the box, its axioms (CLEAN vs sorryAx), newest file first.
# Usage on box: bash /root/arena/solve/bsd_board.sh
cd /root/arena
echo "== WeakBSD theorems by file (newest 25 files that state one) =="
for f in $(ls -t solve/*.lean race2/*.lean 2>/dev/null | head -400); do
  if grep -q "WeakBSD" "$f" 2>/dev/null; then
    names=$(grep -B6 "WeakBSD" "$f" | grep -oE "^theorem [A-Za-z0-9_'.]+" | awk '{print $2}' | sort -u | tr '\n' ' ')
    [ -n "$names" ] && echo "$(stat -c %y "$f" | cut -c1-16) $f :: $names"
  fi
done | head -25
echo
echo "== axiom lines for WeakBSD closers in volley logs (newest 40 logs) =="
for l in $(ls -t solve/volley_out/*.log race2/*.log 2>/dev/null | head -40); do
  grep -hE "'[A-Za-z0-9_.]*([Ww]eak[Bb][Ss][Dd]|_close|weakBSD)[A-Za-z0-9_.']*' depends on axioms" "$l" 2>/dev/null | sed "s|^|$(basename $l): |"
done | sort -u | head -60
