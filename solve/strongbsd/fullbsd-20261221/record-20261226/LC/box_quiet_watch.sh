#!/usr/bin/env bash
# box_quiet_watch.sh (615217b5, 12-26): read-only watch of the shared BSD campaign box before a shutdown.
# The box is shared by several sessions; a shutdown while another session is copying its results home, or while its
# computation is still running, would lose that work. This prints one line per check and ends when the box has been
# QUIET for 3 checks in a row (no file transfer, no archive being written, no process above 20% of a processor), or
# after MAX checks. It changes nothing on the box.
# usage: bash LC/box_quiet_watch.sh [max_checks=30] [seconds_between=60]
set -u
K="$HOME/.ssh/oracle_vast_ed25519"; H=root@ssh6.vast.ai; P=15138
MAX="${1:-30}"; EVERY="${2:-60}"; quiet=0
for i in $(seq 1 "$MAX"); do
  out=$(ssh -q -i "$K" -p $P -o ConnectTimeout=20 -o StrictHostKeyChecking=no $H '
    t=$(ps -eo args | grep -E "[s]ftp-server|[s]cp -|[r]sync |^tar |[ /]tar |gzip|zstd" | grep -vc "grep")
    c=$(ps -eo pcpu,args | awk "\$1>20.0" | grep -vE "ps -eo|awk" | wc -l)
    top=$(ps -eo pcpu,etimes,args --sort=-pcpu | sed -n 2p | cut -c1-70)
    echo "transfers=$t busy=$c top=[$top]"' 2>&1)
  rc=$?
  if [ $rc -ne 0 ]; then echo "check $i UNREACHABLE rc=$rc $(date -u +%H:%M:%S)"; quiet=0
  else
    echo "check $i $(date -u +%H:%M:%S) $out"
    if echo "$out" | grep -q "transfers=0 busy=0 "; then quiet=$((quiet+1)); else quiet=0; fi
  fi
  if [ $quiet -ge 3 ]; then echo "QUIET 3 checks in a row"; exit 0; fi
  sleep "$EVERY"
done
echo "NOT QUIET after $MAX checks"; exit 3
