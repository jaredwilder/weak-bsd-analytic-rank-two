"""cone_missing.py - run ON THE BOX (python3 - TARGET_MODULE < LC/cone_missing.py):
size of the import cone of one OAI module and how much of it is NOT compiled there.
Reads source files only; writes nothing. Born step 19 (615217b5): the twist-theorem chain that links L(E,1) to the
curve's period line exists in the library's source but 0 of its 13 files are built on the campaign box."""
import os, re, sys

ROOT = "/root/oai/lean"
BUILD = ROOT + "/.lake/build/lib/lean"
target = sys.argv[1] if len(sys.argv) > 1 else "OAI.NumberTheory.Transcendence.Proofs.JointPeriods"
IMP = re.compile(r"^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)")


def src(mod):
    p = os.path.join(ROOT, mod.replace(".", "/") + ".lean")
    return p if os.path.exists(p) else None


seen, todo, missing, lines, bytes_ = set(), [target], [], 0, 0
while todo:
    m = todo.pop()
    if m in seen or not m.startswith("OAI."):
        continue
    seen.add(m)
    p = src(m)
    if p is None:
        continue
    built = os.path.exists(os.path.join(BUILD, m.replace(".", "/") + ".olean"))
    n = 0
    with open(p, encoding="utf-8", errors="replace") as fh:
        for ln in fh:
            n += 1
            mm = IMP.match(ln)
            if mm:
                todo.append(mm.group(1))
    if not built:
        missing.append(m)
        lines += n
        bytes_ += os.path.getsize(p)
print("TARGET %s" % target)
print("OAI modules in its import cone: %d" % len(seen))
print("NOT compiled on this box: %d (%d source lines, %.1f MB)" % (len(missing), lines, bytes_ / 1e6))
tops = {}
for m in missing:
    k = ".".join(m.split(".")[:5])
    tops[k] = tops.get(k, 0) + 1
for k, v in sorted(tops.items(), key=lambda kv: -kv[1])[:12]:
    print("  %5d  %s" % (v, k))
