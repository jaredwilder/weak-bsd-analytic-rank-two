#!/usr/bin/env bash
# race/fire.sh <file.lean> - session f6e739f4's lane: shot -> /root/arena/race2/, compiled read-only at the arena pin.
# Prints kernel output and a LEAN_RESULT line (CLEAN = exit 0, no error, no sorry).
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; box="$here/../../box.sh"; f="$1"; name="$(basename "$f")"
bash "$box" run "mkdir -p /root/arena/race2" >/dev/null
bash "$box" put "$f" "/root/arena/race2/$name" > /dev/null
out="$(bash "$box" run "cd /root/arena/slots/fable-bsd/.oma/formal-conjectures && timeout 900 lake env lean /root/arena/race2/$name 2>&1")"; rc=$?
printf '%s\n' "$out" | cut -c1-700 | head -"${NOUT:-80}"
if [ $rc -eq 0 ] && ! printf '%s' "$out" | grep -qE "error|declaration uses 'sorry'"; then echo "LEAN_RESULT $name CLEAN"; else echo "LEAN_RESULT $name ERROR rc=$rc"; fi
