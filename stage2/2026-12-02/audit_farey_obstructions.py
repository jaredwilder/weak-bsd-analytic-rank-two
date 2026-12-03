#!/usr/bin/env python3
"""Stage 2 Pass 4 exact-integer audit for the archived Gamma0(32) certificate engine.

- Independently enumerates Tunnell's two ternary quadratic-form counts.
- Checks all 403 saved odd-squarefree classification labels.
- Checks all 62 saved obstruction vectors, including their *full 48 coordinates*.
- Runs PARI/GP exact rank/Smith-normal-form on the 48x96 Manin relation matrix.
- Checks PARI's independently implemented full modular-symbol dimension for level 32.

Does not prove the identities for all n, all 403 analytic ranks, or a full Lean theorem.
"""
import argparse
import ast
import functools
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[2]
BASE = ROOT / "oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41"


@functools.lru_cache(None)
def ternary(n, c):
    z = 0
    q = math.isqrt(n)
    for x in range(-q, q + 1):
        for y in range(-q, q + 1):
            t = n - x*x - 2*y*y
            if t < 0 or t % c:
                continue
            a = math.isqrt(t//c)
            if c*a*a == t:
                z += 1 if a == 0 else 2
    return z


def is_squarefree(n):
    k = 2
    while k*k <= n:
        if n % (k*k) == 0:
            return False
        k += 1
    return True


def matrix_invariants(base):
    src = (base / "genN.py").read_text()
    d = {}
    for key in ("S", "U", "U2"):
        m = re.search(r"^" + key + r"=(\[.*\])$", src, re.M)
        if not m:
            raise ValueError(f"missing relation table {key}")
        d[key] = ast.literal_eval(m[1])
        assert len(d[key]) == 48
    columns = [[i, d["S"][i]] for i in range(48)] + [
        [i, d["U"][i], d["U2"][i]] for i in range(48)
    ]
    rows = [[col.count(i) for col in columns] for i in range(48)]
    mat = "[" + ";".join(",".join(str(v) for v in row) for row in rows) + "]"
    program = ("M=" + mat + ";\n"
               'print(Str("matrix_rank=",matrank(M)));\n'
               'print(Str("snf=",matsnf(M)));\n'
               'print(Str("pari_ms_dim=",msdim(msinit(32,2))));\n')
    p = subprocess.run(["gp", "-q"], input=program, text=True, capture_output=True, timeout=50)
    if p.returncode:
        raise RuntimeError(f"PARI failed: {p.stderr}")
    m = re.search(r"matrix_rank=(\d+)", p.stdout)
    f = re.search(r"snf=(\[[^\]]+\])", p.stdout)
    g = re.search(r"pari_ms_dim=(\d+)", p.stdout)
    if not (m and f and g):
        raise ValueError(f"Unexpected PARI output {p.stdout}")
    factors = ast.literal_eval(f[1])
    rank, dimension = int(m[1]), int(g[1])
    if len(factors) != 48 or factors.count(0) != 9 or factors.count(1) != 39 or rank != 39 or dimension != 9:
        raise AssertionError(f"Unexpected exact SNF and independent dimension: {p.stdout}")
    return dict(shape=[48,96],rank=rank,smith_invariant_factors=factors,
                free_rank=9,torsion_invariants=[],pari_weight2_modular_symbols_dimension=dimension,
                math="Z^48 / image(A) = Z^9 as an abstract abelian group; FULL quotient is NOT 2D")


def verify(base):
    sweep = (base / "sweepK.log").read_text()
    entries = re.findall(r"N=(\d+) (CERT|OBSTRUCTION) rank=(\d+)", sweep)
    if len(entries) != 403:
        raise AssertionError(f"Expected 403 archived entries; got {len(entries)}")
    nlist = [int(n) for n,_,_ in entries]
    expected = [n for n in range(3,1000,2) if is_squarefree(n)]
    if nlist != expected:
        raise AssertionError("Sweep does not exhaust odd squarefree n in [3,1000)")
    labels = {"CERT": 0, "OBSTRUCTION": 0}
    mismatch = []
    for ns, lbl, rank in entries:
        n = int(ns)
        if rank != "39":
            raise AssertionError(f"Unexpected historic relation rank for n={n}: {rank}")
        a, b = ternary(n,8), ternary(n,32)
        calculated = "CERT" if a == 2*b else "OBSTRUCTION"
        labels[lbl] += 1
        if lbl != calculated:
            mismatch.append((n,lbl,calculated,a,b))
    if mismatch:
        raise AssertionError(f"Contradictions: {mismatch[:10]}")

    files = sorted(base.glob("resK*.json"), key=lambda p:int(re.fullmatch(r"resK(\d+)\.json",p.name)[1]))
    if len(files) != 62:
        raise AssertionError(f"Expected 62 saved residuals; found {len(files)}")
    directions = {1:(1,-1,-1,1),3:(-1,-1,1,1)}
    by_class = {"1mod8":0,"3mod8":0}
    off=[]
    for f in files:
        n = int(re.fullmatch(r"resK(\d+)\.json",f.name)[1])
        j = json.loads(f.read_text())
        v = j["res"]
        if j["N"] != n or len(v) != 48 or n >= 400 or not is_squarefree(n):
            off.append((n,"bad-shape-or-n"))
            continue
        d = (ternary(n,8)-2*ternary(n,32))
        if n%8 not in directions or d*d%16:
            off.append((n,"invalid-class-or-factor"))
            continue
        k=d*d//16
        expected=[0]*48
        expected[41:45]=[q*k for q in directions[n%8]]
        if v != expected:
            off.append((n,"incorrect-48-entry-residual",v[41:45],expected[41:45]))
        by_class[str(n%8)+"mod8"]+=1
    if off:
        raise AssertionError(f"Residuals disagree: {off[:10]}")
    return dict(
        boundary="Exact archived sample, not a proof for all n or independently recomputed analytic L-ranks",
        archived_sample_n=403,certificates=labels["CERT"],obstructions=labels["OBSTRUCTION"],
        independent_quadratic_form_classification_agreement=403,
        saved_exact_residual_vectors=62,
        full_48_coordinate_residual_formula_agreement=62,
        observed_by_residue_class=by_class,
        residual_formula={
            "A(n)":"# solutions x^2 + 2y^2 + 8z^2 = n",
            "B(n)":"# solutions x^2 + 2y^2 + 32z^2 = n",
            "indexing":"0-based, only coordinates 41,42,43,44",
            "n_mod8_eq_1":"(A(n)-2B(n))^2 / 16 * (1,-1,-1,1)",
            "n_mod8_eq_3":"(A(n)-2B(n))^2 / 16 * (-1,-1,1,1)",
            "scope":"observed and independently matched all 62 saved residual examples"},
        source_sha256={
            f:hashlib.sha256((base/f).read_bytes()).hexdigest()
            for f in ("sweepK.log","genN.py","genR.py")
        },
        matrix=matrix_invariants(base)
    )


def main():
    a=argparse.ArgumentParser()
    a.add_argument("--base",type=Path,default=BASE)
    a.add_argument("--output",type=Path)
    opt=a.parse_args()
    data=verify(opt.base)
    s=json.dumps(data,sort_keys=True,indent=2)+"\n"
    if opt.output:
        opt.output.write_text(s)
    print(s)


if __name__=="__main__":
    main()
