"""Slim modularity shot v2 (/kbk process r3, 12-22): the .assembled closure across EVERY OpenAI Proofs file.

Run ON THE BOX (cwd /root/oai/lean):  python3 -u compose_slim2.py ALC1e_fullBSD_Q.lean ALC1g_fullBSD_Q.lean
r2 inlined only ZetaAndCurvePeriods' theorems; 32 kernel errors were .assembled steps defined in other Proofs files.
v2: index every `theorem X.assembled` in OAI/NumberTheory/Transcendence/Proofs/*.lean; walk the closure of
ModularityTheorem.assembled; a Proofs module that already has an .olean is IMPORTED whole, the rest are INLINED in
dependency order; every non-.assembled OAI constant they call is resolved to its defining module and imported.
Refuses if an import lacks an .olean or a constant cannot be resolved. Refuses to overwrite.
"""
import glob
import os
import re
import sys

src, dst = sys.argv[1], sys.argv[2]
if os.path.exists(dst):
    sys.exit("refuse to overwrite " + dst)
OL = ".lake/build/lib/lean/"
CONST = re.compile(r"@?(OAI(?:\.[A-Za-z_][\w']*)+)")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+([^\s:\[\(\{]+)", re.M)
NS = re.compile(r"^\s*namespace\s+(\S+)", re.M)


def built(mod):
    return os.path.isfile(OL + mod.replace(".", "/") + ".olean")


body, owner, order = {}, {}, []
for p in sorted(glob.glob("OAI/NumberTheory/Transcendence/Proofs/*.lean")):
    t = open(p, encoding="utf-8").read()
    mod = p[:-5].replace("/", ".")
    ms = list(re.finditer(r"^theorem\s+(\S+)", t, re.M))
    for i, m in enumerate(ms):
        end = ms[i + 1].start() if i + 1 < len(ms) else len(t)
        n = m.group(1).split(".{")[0]
        if n in body:
            continue
        body[n] = re.split(r"^end\s*$", t[m.start():end], flags=re.M)[0].rstrip() + "\n"
        owner[n] = mod
        order.append(n)
root = "OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled"
need, st, called = set(), [root], set()
while st:
    n = st.pop()
    if n in need:
        continue
    if n not in body:
        called.add(n)
        continue
    need.add(n)
    if built(owner[n]):
        continue  # imported whole; its own imports carry the rest
    for c in CONST.findall(body[n].split(":=", 1)[1]):
        (st.append(c) if c.endswith(".assembled") else called.add(c))
imp_proofs = sorted({owner[n] for n in need if built(owner[n])})
inline = [n for n in need if not built(owner[n])]
print("CLOSURE", len(need), "| imported Proofs modules", imp_proofs, "| inlined", len(inline))

# topological order of the inlined theorems (a step must follow every .assembled it uses)
deps = {n: [c for c in CONST.findall(body[n].split(":=", 1)[1]) if c in set(inline)] for n in inline}
done, seq = set(), []


def visit(n, path=()):
    if n in done:
        return
    if n in path:
        sys.exit("cycle at " + n)
    for d in deps[n]:
        visit(d, path + (n,))
    done.add(n)
    seq.append(n)


for n in sorted(inline, key=order.index):
    visit(n)

# resolve called constants to defining modules - EXACT first, from Lean's own .ilean files (r3: the text resolver sent
# Betti.Purity.assemblyStep to PeriodRelations.EtaleSupport.Purity and GLq.Theory to CentralLift on name collisions)
import json
exact = {}
for p in glob.glob(OL + "OAI/NumberTheory/Transcendence/**/*.ilean", recursive=True):
    try:
        j = json.load(open(p, encoding="utf-8"))
    except Exception:
        continue
    mod = j.get("module") or p[len(OL):-6].replace("/", ".")
    for k in (j.get("decls") or {}):  # Lean 4.34 ilean: "decls" = {full name: range} of what THIS module defines
        exact.setdefault(k, mod)
print("ILEAN INDEX", len(exact), "constants")
index = {}
for dp, _d, fs in os.walk("OAI/NumberTheory/Transcendence"):
    if "/Proofs" in dp.replace("\\", "/"):
        continue
    for fn in fs:
        if not fn.endswith(".lean"):
            continue
        p = os.path.join(dp, fn).replace("\\", "/")
        t = open(p, encoding="utf-8", errors="replace").read()
        nss = [(m.start(), m.group(1)) for m in NS.finditer(t)]
        mod = p[:-5].replace("/", ".")
        for m in DECL.finditer(t):
            ns = ""
            for pos, x in nss:
                if pos < m.start():
                    ns = x
            nm = m.group(1)
            if nm.startswith("OAI."):
                full = nm
            elif ns.startswith("OAI"):
                full = ns + "." + nm
            elif ns:
                full = "OAI.NumberTheory.Transcendence." + ns + "." + nm
            else:
                full = "OAI.NumberTheory.Transcendence." + nm
            index.setdefault(full, mod)
mods, unres = set(), []
for c in sorted(called):
    m = exact.get(c) or index.get(c)
    if m is None:
        last2 = ".".join(c.split(".")[-2:])
        cand = sorted({v for k, v in index.items() if k.endswith("." + last2)})
        m = cand[0] if len(cand) == 1 else None
    (mods.add(m) if m else unres.append(c))


def resolve2(c):
    """file that writes `theorem <Pen>.<last>` or opens a namespace ending in <Pen> holding `<last>`; path-scored."""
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
            tt = open(p, encoding="utf-8", errors="replace").read()
            if re.search(r"(theorem|lemma|def)\s+" + re.escape(pen + "." + last) + r"\b", tt) or (
                    re.search(r"namespace\s+(\S+\.)?" + re.escape(pen) + r"\s*$", tt, re.M)
                    and re.search(r"(theorem|lemma|def)\s+" + re.escape(last) + r"\b", tt)):
                mod = p[:-5].replace("/", ".")
                score = sum(1 for x in parts[3:-1] if x in mod.split("."))
                hits.append((score, mod))
    hits.sort(reverse=True)
    return hits[0][1] if hits else None


still = []
for c in unres:
    m = resolve2(c)
    (mods.add(m) if m else still.append(c))
unres = still
mods |= set(imp_proofs)
mods.add("OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates")
miss = sorted(m for m in mods if not built(m))
print("IMPORTS", len(mods), "| missing olean", len(miss), miss[:6], "| unresolved", len(unres), unres[:6])
if miss or unres:
    sys.exit(2)

t = open(src, encoding="utf-8").read()
for zl in ("public import OAI.NumberTheory.Transcendence.Proofs.ZetaAndCurvePeriods\n",
           "public import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates\n"):
    # r4: any shot (ALC*, OM31a, ...) - ZetaAndCurvePeriods must be imported once; PeriodComparisonEstimates may be absent
    if "ZetaAndCurvePeriods" in zl:
        assert t.count(zl) == 1, zl
    t = t.replace(zl, "")
stem = os.path.basename(src)[:-5]
lines = t.split("\n")
last_imp = max(i for i, l in enumerate(lines) if re.match(r"^(public )?import\s", l))
block = ("".join("public import %s\n" % m for m in sorted(mods)) +
         "\n/-! OpenAI's modularity chain: %d .assembled steps inlined from OAI/NumberTheory/Transcendence/Proofs/*.lean in\n"
         "dependency order (closure of ModularityTheorem.assembled; built Proofs modules imported whole). -/\n"
         "public section\n%send\n" % (len(seq), "".join(body[n] for n in seq)))
lines.insert(last_imp + 1, block)
out = "\n".join(lines).replace(stem, os.path.basename(dst)[:-5])
open(dst, "w", encoding="utf-8").write(out)
print("WROTE", dst, "inlined", len(seq), "imports", len(mods))
