#!/usr/bin/env bash
# fire.sh <file.lean> - one call: copy a shot to the arena box and run the Lean kernel on it at the arena pin.
# Prints the kernel output and a LEAN_RESULT line (CLEAN when lean exits 0 with no 'error' and no 'sorry').
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
box="$here/../../box.sh"
f="$1"; name="$(basename "$f")"
bash "$box" put "$f" "/root/arena/solve/$name" > /dev/null
out="$(bash "$box" run "cd /root/arena/slots/fable-bsd/.oma/formal-conjectures && timeout 500 lake env lean /root/arena/solve/$name 2>&1")"
rc=$?
printf '%s\n' "$out" | cut -c1-400 | head -60
# errors can sit past line 60 (long files): always print every error line with context
printf '%s\n' "$out" | grep -n -A4 "error" | cut -c1-400 | head -80
if [ $rc -eq 0 ] && ! printf '%s' "$out" | grep -qE "error|declaration uses 'sorry'"; then echo "LEAN_RESULT $name CLEAN"; else echo "LEAN_RESULT $name ERROR rc=$rc"; fi
