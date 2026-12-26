#!/usr/bin/env bash
# lc_hole.sh (kbk process, 615217b5, 12-24): print the kernel's own words for the lattice hole of one fired LC head.
# usage (from solve-strongbsd-20261221):  bash LC/lc_hole.sh LC15a        (reads logs/LC15a_fullBSD_Q.log)
# Prints the error line of the LATTICE block, every `case` name in it and every goal from its turnstile to the
# blank line; then one line per case with the first goal line - the text the /solve judge reads as that goal's
# signature.
# v2 (step 17): the lattice block is found BY NAME - the last "unsolved goals" error whose block holds a
# `case Q2a_` other than Q2a_anchor_S_zero. v1 took "the last error but one", which was right only while the
# L(E,1)=0 hole existed; on LC22a (6 errors) it printed the rank-1 goal instead. Falls back to v1's rule when
# no named case is found.
set -u
cd "$(dirname "$0")/.."
s="$1"; log="logs/${s}_fullBSD_Q.log"
[ -f "$log" ] || { echo "NO LOG $log"; exit 2; }
n=$(grep -c "error: unsolved goals" "$log")
[ "$n" -ge 1 ] || { echo "NO unsolved-goals error in $log"; grep -n "error" "$log" | sed -n 1,5p; exit 3; }
L=$(awk '/error: unsolved goals/{cur=NR} /^case Q2a_/ && $2!="Q2a_anchor_S_zero"{hit=cur} END{print hit+0}' "$log")
if [ "$L" -eq 0 ]; then
  [ "$n" -ge 2 ] || { echo "ONLY $n unsolved-goals errors and no named lattice case in $log"; exit 3; }
  L=$(grep -n "error: unsolved goals" "$log" | sed -n "$((n-1))p" | cut -d: -f1)
fi
awk -v L="$L" 'NR==L{print} NR>L && /^case Q2a_/{c=1; print} NR>L && c && /⊢/{p=1} NR>L && p{print} NR>L && p && /^$/{p=0; c=0} NR>L && /error:/{exit}' "$log" | cut -c1-300
echo "--- signatures (first goal line per named case)"
awk -v L="$L" 'NR>L && /^case /{c=$2} NR>L && /⊢/ && c ~ /^Q2a_/{print c ": " $0} NR>L && /error:/{exit}' "$log" | cut -c1-200
echo "--- errors in file: $n unsolved goals, $(grep -c 'error' "$log") error lines total"
