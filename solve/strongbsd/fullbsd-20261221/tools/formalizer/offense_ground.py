"""offense_ground.py - the Frontier Formalizer's closing organ: fill every statement capsule's `mathlib_grounding`
slot with the library declarations most likely to CLOSE it, then hand the grounded capsules to the prover.

MACHINE-GAP: premise_fuse.select (the canonical premise ranker, via oracle.sequitur.workers.premise_block) -> it ranks
Mathlib only, never OpenAI's library where today's closers live, and on this PC its index raises INDEX_UNAVAILABLE
(oracle/evidence/erdos-closer/premise-index/mathlib.tsv missing); the capsule grounding slot was never wired to it.
This tool calls premise_fuse when its index exists and adds the OpenAI channel it lacks.

Why: `statement_compiler.capsule(..., grounding=...)` has always had a slot for closers, and no run ever filled it
(the strong-BSD capsules of 12-22 all read `"mathlib_grounding": []`). The Formalizer froze faithful targets and the
slot for closers stayed empty; every closer was then found by hand by reading the module a source cites. This tool
does that reading.

Channels (deterministic, zero model):
  CITED    dotted names written in the capsule (statement, vocabulary, declared dependencies) are resolved against the
           OpenAI declaration map; every module in the cited module's directory joins the neighbourhood.
  LEXICAL  the statement's words, widened by a fixed math vocabulary map, scored by IDF-weighted token overlap against
           every OpenAI and Mathlib name (premise_fuse's Mathlib ranking is merged in when its index is present).
Ranking: neighbourhood names first (by lexical score inside), then the global lexical list; top K per capsule.

  python oracle/frontier_formalizer/offense_ground.py ground --capsules DIR [DIR ...] --oai OAI.tsv.gz \
      --mathlib MATHLIB.idx --k 60 --out OUTDIR [--gold GOLD.json] [--ks 20,60,200]
  python oracle/frontier_formalizer/offense_ground.py --selftest
"""
from __future__ import annotations

import argparse
import collections
import glob
import gzip
import json
import math
import os
import random
import re
import sys

SYN = {
    "integral": ["integral", "setintegral", "ioi", "intervalintegral", "integrable", "integrableon"],
    "substitution": ["comp", "mul", "left", "smul"],
    "q-series": ["hassum", "qexpansion", "qparam", "coeff"],
    "series": ["hassum", "tsum", "summable"],
    "determines": ["unique", "ext", "eq", "injective"],
    "coefficients": ["coeff", "coefficient", "tune"],
    "upper": ["upperhalfplane"], "half-plane": ["upperhalfplane"],
    "limit": ["tendsto", "lim", "nhds", "nhdswithin"],
    "vanishes": ["tendsto", "zero", "atiminfty"], "cusp": ["cusp", "cuspform", "atiminfty"],
    "primitive": ["eichler", "primitive", "hasderivat", "deriv"],
    "derivative": ["deriv", "hasderivat"], "mellin": ["mellin", "mellinconvergent"],
    "symbol": ["symbol", "econst"], "period": ["period", "periodlattice", "realperiod"],
    "lattice": ["lattice", "period", "zlattice"], "euler": ["euler", "hasprod", "localfactor"],
    "product": ["hasprod", "prod"], "entire": ["differentiable", "analyticonnhd"],
    "continuation": ["eq", "eventuallyeq", "analyticonnhd"],
    "fricke": ["fricke", "invert"], "hecke": ["hecke", "eichler"],
    "hasse": ["hasse", "card"], "newform": ["newform", "form"],
    "modular": ["modularity", "modular", "cuspform"], "real": ["re", "real"],
    "rational": ["rat", "num", "den"], "decay": ["exp", "decay", "isbigo", "rapid"],
}
STOP = set("the a an of and or for every is are by with to in on at as its it be this that from same both one".split())


def toks_name(name: str) -> list[str]:
    out = []
    for part in re.split(r"[._']", name):
        for w in re.findall(r"[A-Z]+(?=[A-Z][a-z])|[A-Z]?[a-z]+|[A-Z]+|\d+", part):
            out.append(w.lower())
        if part:
            out.append(part.lower())
    return out


def toks_text(text: str) -> list[str]:
    t = text.replace("\\int", " integral ").replace("\\lim", " limit ").replace("\\sum", " series ")
    t = re.sub(r"\\[a-zA-Z]+", " ", t)
    out = []
    for w in (x.lower() for x in re.findall(r"[A-Za-z][A-Za-z\-]+", t)):
        if w in STOP or len(w) < 3:
            continue
        out.append(w)
        out.extend(SYN.get(w, []))
    return out


def cited_names(text: str) -> set[str]:
    return set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+", text))


def load_oai(path: str) -> list[tuple[str, str]]:
    op = gzip.open if path.endswith(".gz") else open
    rows = []
    with op(path, "rt", encoding="utf-8") as f:
        for line in f:
            mod, _, dec = line.rstrip("\n").partition("\t")
            if dec and "._" not in dec and not dec.split(".")[-1].startswith("_"):
                rows.append((mod, dec))
    return rows


def load_mathlib(path: str) -> list[str]:
    return [w for w in open(path, encoding="utf-8").read().split() if w and not w.startswith("$")]


def premise_fuse_names(text: str, name: str, k: int) -> list[str]:
    """the canonical Mathlib ranker, when its index exists on this machine; [] otherwise (a help, never a gate)"""
    try:
        from oracle.frontier_formalizer.premise_fuse import select
        return [str(x) for x in list(select(text, name=name, k=k))[:k]]
    except Exception:  # noqa: BLE001
        return []


class Index:
    def __init__(self, oai: list[tuple[str, str]], mathlib: list[str]):
        self.mod_of = {d: m for m, d in oai}
        self.by_dir = collections.defaultdict(list)
        for m, d in oai:
            self.by_dir[m.rsplit(".", 1)[0]].append(d)
        self.names = list(dict.fromkeys([d for _, d in oai] + mathlib))
        self.ntok = {n: set(toks_name(n)) for n in self.names}
        df = collections.Counter(t for s in self.ntok.values() for t in s)
        total = len(self.names)
        self.idf = {t: math.log(total / (1 + c)) for t, c in df.items()}
        self.suffix = collections.defaultdict(list)
        for n in self.names:
            parts = n.split(".")
            for i in range(len(parts)):
                self.suffix[".".join(parts[i:])].append(n)

    def score(self, name: str, q: collections.Counter) -> float:
        return sum(self.idf.get(t, 0.0) * min(q[t], 2) for t in self.ntok[name] if t in q)

    def resolve(self, short: str) -> list[str]:
        return self.suffix.get(short, [])

    def add_type_closure(self, path: str) -> None:
        """TYPES channel: `const<TAB>module` rows printed by the kernel environment for the constants a cited theorem's
        type mentions (unfolded through definitions). Their module directories join every citing capsule's neighbourhood."""
        self.type_dirs = sorted({ln.rstrip("\n").split("\t")[1].rsplit(".", 1)[0]
                                 for ln in open(path, encoding="utf-8") if "\t" in ln})

    def ground(self, text: str, k: int, label: str = "") -> tuple[list[str], dict]:
        q = collections.Counter(toks_text(text))
        cites = cited_names(text)
        hood = []
        if cites and getattr(self, "type_dirs", None):
            for dname in self.type_dirs:
                hood.extend(self.by_dir.get(dname, []))
        for c in cites:
            for full in self.resolve(c):
                m = self.mod_of.get(full)
                if m:
                    hood.extend(self.by_dir[m.rsplit(".", 1)[0]])
        hood = list(dict.fromkeys(hood))
        hood_ranked = sorted(hood, key=lambda n: -self.score(n, q))
        glob_ranked = sorted(self.names, key=lambda n: -self.score(n, q))[: max(4 * k, 400)]
        pf = premise_fuse_names(text, label, 64)
        half = k // 2
        out = list(dict.fromkeys(hood_ranked[:half] + pf[: k // 4] + glob_ranked))[:k]
        return out, {"cited": sorted(cites), "neighbourhood": len(hood), "premise_fuse": len(pf),
                     "hood_ranked": hood_ranked, "glob_ranked": glob_ranked}


def capsule_text(c: dict) -> str:
    parts = [c.get("source_statement", "")]
    for key in ("vocabulary", "declared_dependencies"):
        for v in c.get(key) or []:
            parts.append(v.get("statement", ""))
    return "\n".join(parts)


def label_of(c: dict) -> str:
    m = re.search(r"\\label\{([^}]+)\}", c.get("source_statement", ""))
    return m.group(1) if m else c.get("node_id", "")


def recall(ranked: list[str], gold_full: list[list[str]], k: int) -> tuple[int, int]:
    top = set(ranked[:k])
    return (sum(1 for alts in gold_full if alts and any(a in top for a in alts)),
            sum(1 for alts in gold_full if alts))


def cmd_ground(a) -> int:
    idx = Index(load_oai(a.oai), load_mathlib(a.mathlib))
    if a.type_closure:
        idx.add_type_closure(a.type_closure)
        print(f"types channel: {len(idx.type_dirs)} directories from {a.type_closure}", flush=True)
    print(f"index: {len(idx.names)} names ({len(idx.mod_of)} OpenAI)", flush=True)
    gold = json.load(open(a.gold, encoding="utf-8")) if a.gold else {}
    ks = [int(x) for x in a.ks.split(",")]
    if os.path.exists(os.path.join(a.out, "ground_report.json")):
        print("REFUSE: out dir already holds a report", a.out)
        return 2
    rows = []
    for d in a.capsules:
        for f in sorted(glob.glob(os.path.join(d, "statement-capsules", "*.json"))):
            c = json.load(open(f, encoding="utf-8"))
            lab = label_of(c)
            ranked, info = idx.ground(capsule_text(c), max(ks + [a.k]), lab)
            g = dict(c)
            g["mathlib_grounding"] = ranked[: a.k]
            g["offense_ground"] = {"cited": info["cited"], "neighbourhood": info["neighbourhood"], "k": a.k}
            sub = os.path.join(a.out, os.path.basename(os.path.normpath(d)), "statement-capsules")
            os.makedirs(sub, exist_ok=True)
            json.dump(g, open(os.path.join(sub, os.path.basename(f)), "w", encoding="utf-8"), indent=1, ensure_ascii=False)
            row = {"capsule": os.path.basename(os.path.normpath(d)) + "/" + c.get("node_id", ""), "label": lab,
                   "cited": len(info["cited"]), "hood": info["neighbourhood"], "premise_fuse": info["premise_fuse"]}
            if lab in gold:
                gf = [idx.resolve(s) for s in gold[lab]]
                row["gold"] = len(gold[lab])
                row["unresolved"] = [s for s, r in zip(gold[lab], gf) if not r]
                for kk in ks:
                    row[f"r@{kk}"] = recall(ranked, gf, kk)
                    row[f"hood@{kk}"] = recall(info["hood_ranked"], gf, kk)
                    row[f"lex@{kk}"] = recall(info["glob_ranked"], gf, kk)
                row["random@%d" % ks[-1]] = recall(random.Random(7).sample(idx.names, ks[-1]), gf, ks[-1])
            rows.append(row)
            print(json.dumps(row), flush=True)
    if gold:
        print("TOTALS (hits/resolvable gold, every gold capsule):")
        for kk in ks:
            print("  " + "  ".join(
                f"{ch}@{kk}: {sum(r[f'{ch}@{kk}'][0] for r in rows if f'{ch}@{kk}' in r)}/"
                f"{sum(r[f'{ch}@{kk}'][1] for r in rows if f'{ch}@{kk}' in r)}" for ch in ("r", "hood", "lex")))
        key = "random@%d" % ks[-1]
        print(f"  {key} (negative control): {sum(r[key][0] for r in rows if key in r)}/"
              f"{sum(r[key][1] for r in rows if key in r)}")
    json.dump(rows, open(os.path.join(a.out, "ground_report.json"), "w"), indent=1)
    return 0


def selftest() -> int:
    oai = [("OAI.X.Classic.Cadence", "OAI.X.Classic.Cadence.fe"), ("OAI.X.Classic.Cadence", "OAI.X.Classic.Cadence.plain_eq"),
           ("OAI.X.Classic.Song", "OAI.X.Classic.Atlas.euler"), ("OAI.Y.Other", "OAI.Y.Other.unrelated")]
    ml = ["MeasureTheory.integral_comp_mul_left_Ioi", "HasSum.unique", "Nat.succ_le"]
    idx = Index(oai, ml)
    r, info = idx.ground("by substitution of the integral, using X.Classic.Cadence.fe", 4)
    checks = [
        "OAI.X.Classic.Atlas.euler" in info["hood_ranked"],        # a cited module pulls in its whole directory
        "MeasureTheory.integral_comp_mul_left_Ioi" in r,           # lexical finds the substitution lemma
        "OAI.Y.Other.unrelated" not in info["hood_ranked"],        # other directories stay out
        idx.resolve("Cadence.fe") == ["OAI.X.Classic.Cadence.fe"], # suffix resolution
        recall(r, [idx.resolve("integral_comp_mul_left_Ioi")], 4) == (1, 1),
    ]
    print(f"selftest {sum(checks)}/{len(checks)}")
    return 0 if all(checks) else 1


def main(argv=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", nargs="?", default="ground")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--capsules", nargs="*", default=[])
    ap.add_argument("--oai")
    ap.add_argument("--mathlib")
    ap.add_argument("--k", type=int, default=60)
    ap.add_argument("--ks", default="20,60,200")
    ap.add_argument("--out")
    ap.add_argument("--gold")
    ap.add_argument("--type-closure", dest="type_closure")
    a = ap.parse_args(argv)
    return selftest() if a.selftest else cmd_ground(a)


if __name__ == "__main__":
    sys.exit(main())
