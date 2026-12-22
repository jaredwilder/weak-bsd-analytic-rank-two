"""Slim modularity shot (/kbk process r2, 12-22): ALC1e without the 9,863-module ZetaAndCurvePeriods import.

Run ON THE BOX (cwd /root/oai/lean):  python3 -u compose_slim.py ALC1e_fullBSD_Q.lean ALC1f_fullBSD_Q.lean
Replaces `public import ...Proofs.ZetaAndCurvePeriods` with the modules that DEFINE the constants the needed .assembled
steps call (/root/modularity_cone_modules.txt, with r2's fix: GLq.Theory.assemblyStep lives in Modularity.Aut.LocalAPI,
not Arith.CentralLift.Assembly), and inlines, in ZetaAndCurvePeriods' own order, exactly the .assembled theorems that
ModularityTheorem.assembled reaches. Refuses if any import lacks an .olean. Refuses to overwrite.
"""
import os
import re
import sys

src, dst = sys.argv[1], sys.argv[2]
ZC = "OAI/NumberTheory/Transcendence/Proofs/ZetaAndCurvePeriods.lean"
PC = "OAI/NumberTheory/Transcendence/Proofs/PeriodComparisonEstimates.lean"
CONST = re.compile(r"@?(OAI(?:\.[A-Za-z_][\w']*)+)")
if os.path.exists(dst):
    sys.exit("refuse to overwrite " + dst)

zt = open(ZC, encoding="utf-8").read()
ms = list(re.finditer(r"^theorem\s+(\S+)", zt, re.M))
order, body = [], {}
for i, m in enumerate(ms):
    end = ms[i + 1].start() if i + 1 < len(ms) else len(zt)
    chunk = zt[m.start():end]
    chunk = re.split(r"^end\s*$", chunk, flags=re.M)[0].rstrip() + "\n"
    n = m.group(1).split(".{")[0]
    order.append(n)
    body[n] = chunk
pc_names = set(re.findall(r"^theorem\s+(\S+?)(?:\.\{[^}]*\})?\s*:", open(PC, encoding="utf-8").read(), re.M))
root = "OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled"
need, st = set(), [root]
while st:
    n = st.pop()
    if n in need or n not in body:
        continue
    need.add(n)
    st += [c for c in CONST.findall(body[n].split(":=", 1)[1]) if c.endswith(".assembled")]
inline = [n for n in order if n in need]
print("INLINE", len(inline), "of", len(order), "ZetaAndCurvePeriods theorems")

mods = [l.strip() for l in open("/root/modularity_cone_modules.txt") if l.strip()]
mods = ["OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAPI" if m == "OAI.NumberTheory.Transcendence.Arith.CentralLift.Assembly" else m for m in mods]
mods = sorted(set(mods))
miss = [m for m in mods if not os.path.isfile(".lake/build/lib/lean/" + m.replace(".", "/") + ".olean")]
print("IMPORTS", len(mods), "missing olean", len(miss), miss[:5])
if miss:
    sys.exit(2)

t = open(src, encoding="utf-8").read()
zline = "public import OAI.NumberTheory.Transcendence.Proofs.ZetaAndCurvePeriods\n"
assert t.count(zline) == 1
t = t.replace(zline, "".join("public import %s\n" % m for m in mods), 1)
lines = t.split("\n")
last_imp = max(i for i, l in enumerate(lines) if re.match(r"^(public )?import\s", l))
block = ("\n/-! OpenAI's modularity chain, inlined from Proofs/ZetaAndCurvePeriods.lean (%d of its %d .assembled theorems,\n"
         "exactly those ModularityTheorem.assembled reaches), so the shot needs no ZetaAndCurvePeriods build. -/\n"
         "public section\n%send\n" % (len(inline), len(order), "".join(body[n] for n in inline)))
lines.insert(last_imp + 1, block)
out = "\n".join(lines).replace("ALC1e_fullBSD_Q", "ALC1f_fullBSD_Q")
open(dst, "w", encoding="utf-8").write(out)
print("WROTE", dst, len(out), "chars")
