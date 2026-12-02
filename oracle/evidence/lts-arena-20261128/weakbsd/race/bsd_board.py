#!/usr/bin/env python3
"""BSD box board (kbk process r1): ONE call, on the box, over every Lean shot both sessions fired.

Answers the operator's question "are we closing or bullshitting?" with counts:
  - shots fired, compiled, CLEAN (no sorryAx in any printed axioms, no error)
  - WeakBSD conclusions: how many theorems end in `WeakBSD <curve>` and of those how many are
      SPECIFIC-CURVE (no curve binder) vs GENERAL (curve binder) and how many hypotheses they carry
  - the FROZEN TARGET (universal: every E, no hypotheses beyond IsElliptic): its sorry count
Run: python3 bsd_board.py /root/arena/race2 /root/arena/solve   (stdlib only, ~seconds)
"""
import os, re, sys, json

DIRS = sys.argv[1:] or ["/root/arena/race2", "/root/arena/solve"]
THM = re.compile(r"^(?:theorem|lemma)\s+(\S+)(.*?):=", re.S | re.M)


def outputs_for(path):
    base = path[:-5]
    for cand in (path + ".out", base + ".out", base + ".fire.log"):
        if os.path.exists(cand):
            return cand
    return None


def main():
    rows = []
    for d in DIRS:
        if not os.path.isdir(d):
            continue
        for f in sorted(os.listdir(d)):
            if not f.endswith(".lean"):
                continue
            p = os.path.join(d, f)
            try:
                src = open(p, encoding="utf-8", errors="replace").read()
            except OSError:
                continue
            code = re.sub(r"/-.*?-/", "", src, flags=re.S)
            code = re.sub(r"--[^\n]*", "", code)
            n_sorry = len(re.findall(r"\bsorry\b", code))
            out = outputs_for(p)
            otext = open(out, encoding="utf-8", errors="replace").read() if out else ""
            axioms = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", otext)
            errors = len(re.findall(r": error", otext))
            bsd = []
            for m in THM.finditer(code):
                name, sig = m.group(1), m.group(2)
                if "WeakBSD" not in sig.split(":")[-1] and not re.search(r":\s*\n?\s*WeierstrassCurve\.Affine\.NumberField\.WeakBSD", sig):
                    if "WeakBSD" not in sig:
                        continue
                general = bool(re.search(r"\(E\s*:\s*WeierstrassCurve", sig))
                n_hyp = len(re.findall(r"\(h\w*\s*:", sig))
                bsd.append({"name": name, "general": general, "hyps": n_hyp})
            ax = {n: ("sorryAx" not in a) for n, a in axioms}
            rows.append({"file": p, "sorry": n_sorry, "out": bool(out), "errors": errors,
                         "axioms": ax, "bsd": bsd})
    fired = len(rows)
    compiled = sum(1 for r in rows if r["out"])
    clean_files = sum(1 for r in rows if r["out"] and r["errors"] == 0 and r["axioms"] and all(r["axioms"].values()))
    bsd_all = [(r["file"], b) for r in rows for b in r["bsd"]]
    def is_clean(r, b):
        return r["axioms"].get(b["name"]) is True and r["errors"] == 0
    clean_bsd = [(r["file"], b) for r in rows for b in r["bsd"] if is_clean(r, b)]
    clean_specific = sorted({b["name"] for _, b in clean_bsd if not b["general"] and b["hyps"] == 0})
    clean_general = sorted({(b["name"], b["hyps"]) for _, b in clean_bsd if b["general"]}, key=lambda x: x[1])
    frozen = [(r["file"], b) for r in rows for b in r["bsd"] if b["general"] and b["hyps"] == 0]
    print(f"BOARD dirs={DIRS}")
    print(f"shots .lean={fired} compiled(.out)={compiled} clean_files={clean_files}")
    print(f"WeakBSD theorems={len(bsd_all)} clean={len(clean_bsd)}")
    print(f"CLEAN SPECIFIC-CURVE, 0 hypotheses (unconditional closes): {len(clean_specific)} -> {clean_specific[:12]}")
    print(f"CLEAN GENERAL (curve binder), fewest hypotheses first: {len(clean_general)} -> {clean_general[:8]}")
    print(f"FROZEN-TARGET shaped (general curve, 0 h-hypotheses): {len(frozen)}")
    for f, b in frozen[:10]:
        r = next(x for x in rows if x["file"] == f)
        print(f"   {b['name']}  file={os.path.basename(f)}  sorry_in_file={r['sorry']}  clean={r['axioms'].get(b['name'])}")
    # v2 GAUGE (dedup across copies): every printed axiom line in any output, by theorem name
    ax_all = {}
    for d in DIRS:
        for root, _, files in os.walk(d):
            for f in files:
                if f.endswith((".out", ".log")):
                    try:
                        t = open(os.path.join(root, f), encoding="utf-8", errors="replace").read()
                    except OSError:
                        continue
                    for n, a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", t):
                        ax_all[n] = ax_all.get(n, False) or ("sorryAx" not in a)
    concl = {}
    for r in rows:
        for b in r["bsd"]:
            concl.setdefault(b["name"], b)
    closes = sorted(n for n, ok in ax_all.items() if ok and n in concl and not concl[n]["general"]
                    and concl[n]["hyps"] == 0)
    print(f"GAUGE unique printed theorems={len(ax_all)} clean={sum(ax_all.values())}")
    print(f"GAUGE UNCONDITIONAL CURVE CLOSES (clean, WeakBSD of a named curve/class, 0 hyps): {len(closes)} -> {closes}")
    print("GAUGE FROZEN TARGET weakBSD_universal_two_walls: sorries = modularity, order=rank (open mathematics)")
    json.dump(rows, open("/tmp/bsd_board.json", "w"))


if __name__ == "__main__":
    main()
