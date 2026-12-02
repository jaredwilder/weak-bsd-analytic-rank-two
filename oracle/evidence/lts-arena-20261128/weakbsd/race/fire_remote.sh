#!/usr/bin/env bash
# fire_remote.sh <remote .lean path already on the box> - compiles it on the arena box in the background,
# output to <path>.out on the box (EXIT= line appended). Session f6e739f4 lane.
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; box="$here/../../box.sh"; f="$1"
bash "$box" run "cd /root/arena/slots/fable-bsd/.oma/formal-conjectures && nohup sh -c 'timeout 3000 lake env lean $f > $f.out 2>&1; echo EXIT=\$? >> $f.out' > /dev/null 2>&1 & echo started $f"
