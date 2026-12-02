#!/bin/bash
# Box-side census for bsd_process.py: one line per volley log: <mtime> <verdict> <name> <first sorry/err decl>
cd /root/arena/solve/volley_out || exit 3
for f in *.log; do
  m=$(stat -c %Y "$f")
  if grep -q "error" "$f"; then v=ERROR
  elif grep -q "sorryAx" "$f"; then v=SORRY
  else v=CLEAN; fi
  echo "$m $v ${f%.log}"
done
