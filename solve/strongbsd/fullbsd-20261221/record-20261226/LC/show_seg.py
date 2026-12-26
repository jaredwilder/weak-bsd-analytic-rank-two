"""show_seg.py - print the text of a whole-proof file between two markers (read-only).
  python -u LC/show_seg.py FILE "start marker" "end marker" [max_chars]
The lattice hole lives on ONE tactic line of ~10,000 characters; this prints the stretch you name so a new
proof term can reuse the exact names in scope.  Born step 12 (615217b5)."""
import io, sys

t = io.open(sys.argv[1], encoding="utf-8").read()
a, b = sys.argv[2], sys.argv[3]
n = int(sys.argv[4]) if len(sys.argv) > 4 else 3000
i = t.rfind(a)
if i < 0:
    sys.exit("NO START MARKER %r" % a)
j = t.find(b, i + len(a))
if j < 0:
    j = i + n
print(t[i:min(j + len(b), i + n)])
