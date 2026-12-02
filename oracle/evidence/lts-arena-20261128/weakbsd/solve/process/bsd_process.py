"""BSD process loader (kbk process round 1): where did the box work go - closing or restating?

One call:  python weakbsd/solve/process/bsd_process.py   (run from oracle/evidence/lts-arena-20261128)
Prints: box volley census (CLEAN / SORRY / ERROR per log), local open-gap census (sorry count per .lean),
and the curve-specificity of the closed E5 proof (how much of fin.lean is hard-wired to n = 5).
Writes process/census.json beside itself.
"""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SOLVE = os.path.dirname(HERE)
ARENA = os.path.dirname(os.path.dirname(SOLVE))
BOX = os.path.join(ARENA, "box.sh")
# On Windows, plain "bash" from Python resolves to WSL (System32), which has no box key: census read n=0. Pin Git Bash.
GITBASH = r"C:\Program Files\Git\bin\bash.exe"
BASH = GITBASH if os.path.exists(GITBASH) else "bash"

BOX_CMD = r'''cd /root/arena/solve/volley_out 2>/dev/null || exit 3
for f in *.log; do
  m=$(stat -c %Y "$f")
  if grep -q "error" "$f"; then v=ERROR; elif grep -q "sorryAx" "$f"; then v=SORRY; else v=CLEAN; fi
  echo "$m $v ${f%.log}"
done'''


def box_census():
    try:
        subprocess.run([BASH, BOX, "put", os.path.join(HERE, "census.sh"), "/root/arena/solve/census.sh"],
                       capture_output=True, text=True, timeout=60)
        out = subprocess.run([BASH, BOX, "run", "bash /root/arena/solve/census.sh"],
                             capture_output=True, text=True, timeout=120).stdout
    except Exception as e:  # box unreachable is a finding, not a crash
        return {"error": str(e), "rows": []}
    rows = []
    for line in out.splitlines():
        p = line.split()
        if len(p) == 3 and p[0].isdigit():
            rows.append({"t": int(p[0]), "verdict": p[1], "name": p[2]})
    rows.sort(key=lambda r: r["t"])
    return {"rows": rows}


def local_gaps():
    res = []
    for fn in sorted(os.listdir(SOLVE)):
        if not fn.endswith(".lean"):
            continue
        txt = open(os.path.join(SOLVE, fn), encoding="utf-8", errors="replace").read()
        n_sorry = len(re.findall(r"\bsorry\b", txt))
        if n_sorry:
            names = re.findall(r"theorem\s+(\S+)[^:]*?:[\s\S]*?:= by\s+sorry", txt)
            res.append({"file": fn, "sorry": n_sorry, "gaps": names[:6]})
    return res


def specificity(path):
    if not os.path.exists(path):
        return {"missing": path}
    lines = open(path, encoding="utf-8", errors="replace").read().splitlines()
    decl = [l for l in lines if re.match(r"\s*(theorem|lemma|def|noncomputable def|abbrev|instance)\b", l)]
    e5name = [l for l in decl if re.search(r"E5|Fr5|F5|E32|_5\b|five", l)]
    num = [l for l in lines if re.search(r"(?<![\d.])(5|25|20|400|32|1600)(?![\d.])", l)]
    return {"lines": len(lines), "decls": len(decl), "decls_curve_named": len(e5name),
            "lines_with_curve_numerals": len(num),
            "curve_named_share": round(len(e5name) / max(1, len(decl)), 3)}


def main():
    box = box_census()
    rows = box.get("rows", [])
    tally = {}
    for r in rows:
        tally[r["verdict"]] = tally.get(r["verdict"], 0) + 1
    gaps = local_gaps()
    spec = specificity(os.path.join(SOLVE, "E5_CLOSED", "fin.lean"))
    print(f"BOX volley logs n={len(rows)} {tally} {box.get('error','')}")
    for r in rows[-12:]:
        print(f"  {r['verdict']:6s} {r['name']}")
    print(f"LOCAL files with sorry n={len(gaps)} total_sorry={sum(g['sorry'] for g in gaps)}")
    for g in gaps:
        print(f"  {g['sorry']:3d} {g['file']} {g['gaps']}")
    print(f"E5 fin.lean specificity {spec}")
    json.dump({"box": rows, "tally": tally, "gaps": gaps, "spec": spec},
              open(os.path.join(HERE, "census.json"), "w"), indent=1)


if __name__ == "__main__":
    sys.exit(main())
