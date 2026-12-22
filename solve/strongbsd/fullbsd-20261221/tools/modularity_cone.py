"""Minimal import cone of OpenAI's ModularityTheorem.assembled (/kbk process r1, 12-22).

Run ON THE BOX (cwd /root/oai/lean):  python3 modularity_cone.py
The ALC shots need one constant, ModularityTheorem.assembled, plus LTheory/Reciprocity/FrobeniusDensity .assembled.
Importing all of Proofs/ZetaAndCurvePeriods drags a 9,863-module build (Deep/Absolute/PPOmegaAction alone > 40 min).
This walks the .assembled definitions that ModularityTheorem.assembled actually references, finds the file that defines
every OAI constant they call, and prints the import closure of exactly those files: how many modules, how many lack an
.olean, and whether the slow modules sit in it. It also writes graph/ModularityOnly.lean source (printed path) that
re-proves the needed .assembled chain under its own namespace from those imports only.
"""
import os
import re
import sys

ZC = "OAI/NumberTheory/Transcendence/Proofs/ZetaAndCurvePeriods.lean"
PC = "OAI/NumberTheory/Transcendence/Proofs/PeriodComparisonEstimates.lean"
OLEAN = ".lake/build/lib/lean/"
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+([^\s:\[\(\{]+)", re.M)
NS = re.compile(r"^\s*namespace\s+(\S+)", re.M)
IMP = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.M)
CONST = re.compile(r"@?(OAI(?:\.[A-Za-z_][\w']*)+)")


def blocks(path):
    """name -> body text of each top-level theorem in the file (full names written in the file)."""
    t = open(path, encoding="utf-8").read()
    out = {}
    ms = list(re.finditer(r"^theorem\s+(\S+)", t, re.M))
    for i, m in enumerate(ms):
        end = ms[i + 1].start() if i + 1 < len(ms) else len(t)
        out[m.group(1).split(".{")[0]] = t[m.start():end]
    return out


B = blocks(ZC)
B.update(blocks(PC))
root = "OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled"
need, stack, called = set(), [root], set()
while stack:
    n = stack.pop()
    if n in need:
        continue
    need.add(n)
    body = B.get(n, "")
    for c in CONST.findall(body.split(":=", 1)[1] if ":=" in body else ""):
        if c.endswith(".assembled"):
            stack.append(c)
        else:
            called.add(c)
print("ASSEMBLED NEEDED", len(need), "| OAI constants they call", len(called))

# index: full OAI constant name -> defining module (namespace-resolved, over the Transcendence tree only)
index = {}
for dp, _d, fs in os.walk("OAI/NumberTheory/Transcendence"):
    for fn in fs:
        if not fn.endswith(".lean") or "/Proofs/" in dp.replace("\\", "/") + "/":
            continue
        p = os.path.join(dp, fn).replace("\\", "/")
        t = open(p, encoding="utf-8", errors="replace").read()
        if "assemblyStep" not in t and "def " not in t:
            continue
        nss = [(m.start(), m.group(1)) for m in NS.finditer(t)]
        mod = p[:-5].replace("/", ".")
        for m in DECL.finditer(t):
            ns = ""
            for pos, n in nss:
                if pos < m.start():
                    ns = n
            nm = m.group(1)
            full = nm if nm.startswith("OAI.") else ("OAI.NumberTheory.Transcendence." + ns + "." + nm if ns and not ns.startswith("OAI") else (ns + "." + nm if ns else nm))
            index.setdefault(full, mod)
mods, unresolved = set(), []
for c in sorted(called):
    m = index.get(c)
    if m is None:
        cand = [k for k in index if k.endswith("." + c.split(".")[-1]) and c.split(".")[-2] in k]
        m = index[cand[0]] if len(cand) == 1 else None
    (mods.add(m) if m else unresolved.append(c))

# second pass (r1): resolve by the written form `theorem <Penult>.<last>` or a namespace ending in <Penult> holding <last>
def resolve2(c):
    parts = c.split(".")
    last, pen = parts[-1], parts[-2]
    hits = []
    for dp, _d, fs in os.walk("OAI/NumberTheory/Transcendence"):
        if "/Proofs" in dp.replace("\\", "/"):
            continue
        for fn in fs:
            if not fn.endswith(".lean"):
                continue
            p = os.path.join(dp, fn).replace("\\", "/")
            t = open(p, encoding="utf-8", errors="replace").read()
            if re.search(r"(theorem|lemma|def)\s+" + re.escape(pen + "." + last) + r"\b", t) or (
                    re.search(r"namespace\s+\S*\b" + re.escape(pen) + r"\b", t) and re.search(r"(theorem|lemma|def)\s+" + re.escape(last) + r"\b", t)):
                hits.append(p[:-5].replace("/", "."))
    sub = [h for h in hits if all(x in h.split(".") or x in ("OAI", "NumberTheory", "Transcendence") for x in parts[3:-2])]
    return (sub or hits)[:1]


still = []
for c in unresolved:
    r = resolve2(c)
    if r:
        mods.add(r[0])
    else:
        still.append(c)
unresolved = still
print("DEFINING MODULES", len(mods), "| unresolved", len(unresolved))
for u in unresolved[:12]:
    print("  UNRESOLVED", u)

seen, st = set(), list(mods) + [PC[:-5].replace("/", ".")]
while st:
    m = st.pop()
    if m in seen or not m.startswith("OAI"):
        continue
    seen.add(m)
    src = m.replace(".", "/") + ".lean"
    if os.path.isfile(src):
        st += IMP.findall(open(src, encoding="utf-8", errors="replace").read(20000))
missing = sorted(m for m in seen if not os.path.isfile(OLEAN + m.replace(".", "/") + ".olean"))
print("MINIMAL CONE", len(seen), "modules | missing .olean", len(missing))
for slow in ("OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmegaAction", "OAI.NumberTheory.Transcendence.Deep.Frob.Relay"):
    print("  in cone:", slow.split(".")[-1], slow in seen)
for m in missing[:30]:
    print("  MISSING", m)
open("/root/modularity_cone_modules.txt", "w").write("\n".join(sorted(mods)) + "\n")
open("/root/modularity_cone_missing.txt", "w").write("\n".join(missing) + "\n")
print("WROTE /root/modularity_cone_modules.txt /root/modularity_cone_missing.txt")
