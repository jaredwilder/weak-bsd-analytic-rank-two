#!/usr/bin/env python3
"""Independent exact-arithmetic consistency check of the estate's saved Farey certificates.

Scope: verifies integer 48x96 relation, character-weighted saved paths,
determinants, class labels and boundary endpoints. It does NOT prove that
these finite certificates imply L(E_n,1)=0 or replay Lean dependencies.
"""
import argparse
import ast
import json
import re
from pathlib import Path


DEFAULT_BASE = Path(__file__).resolve().parents[2] / "oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41"


def relation_tables(gen_text):
    tables = {}
    for name in ("S", "U", "U2"):
        m = re.search(r"^" + name + r"=(\[.*\])$", gen_text, re.MULTILINE)
        if not m:
            raise ValueError(f"Cannot locate generator's {name} relation table")
        tables[name] = ast.literal_eval(m.group(1))
        if len(tables[name]) != 48:
            raise ValueError(f"Wrong length for {name}")
    return tables


def check(base: Path, n: int, tables: dict):
    cert = json.loads((base / f"cert{n}.json").read_text())
    if cert["N"] != n:
        raise ValueError(f"N mismatch in cert{n}.json")
    w, x, paths = cert["w"], cert["x"], cert["paths"]
    if len(w) != 48 or len(x) != 96 or len(paths) != n:
        raise ValueError(f"Shape mismatch for n={n}")
    s, u, u2 = tables["S"], tables["U"], tables["U2"]
    relations = [[i, s[i]] for i in range(48)] + [
        [i, u[i], u2[i]] for i in range(48)
    ]
    achieved = [0] * 48
    for coefficient, vertices in zip(x, relations):
        for v in vertices:
            achieved[v] += coefficient
    if achieved != w:
        raise AssertionError(f"Integer relation failed for n={n}")

    pv = [(0, 1), (1, 0)] + [(1, i) for i in range(1, 32)] + [
        (2, i) for i in range(1, 16, 2)
    ] + [(4, i) for i in (1, 3, 5, 7)] + [
        (8, 1), (8, 3), (16, 1)
    ]
    if len(pv) != 48:
        raise AssertionError("48 class representatives missing")
    classmap = {p: i for i, p in enumerate(pv)}

    def canon(c, d):
        return min(((m * c) % 32, (m * d) % 32) for m in range(1, 32, 2))

    weighted = [0] * 48
    edges = 0
    for a, path in enumerate(paths):
        if a == 0:
            character = 0
        else:
            legendre = pow(a, (n - 1) // 2, n)
            character = 1 if legendre == 1 else -1
        if character == 0 and path:
            raise AssertionError(f"Zero-character path for n={n}, a={a}")
        if path and (path[-1][0], path[-1][2]) != (a, n):
            raise AssertionError(f"Wrong cusp endpoint n={n}, a={a}")
        for edge in path:
            if len(edge) != 5:
                raise AssertionError("Malformed edge")
            pn, pp, qn, qp, label = edge
            if pn * qp - pp * qn != 1:
                raise AssertionError(f"Nonunimodular edge n={n}, a={a}")
            if label != classmap[canon(qn, qp)]:
                raise AssertionError(f"Incorrect modulo-32 class for n={n}, a={a}")
            weighted[label] -= character
            edges += 1
    if weighted != w:
        raise AssertionError(f"Character-weighted path mismatch for n={n}")
    return n, edges, sum(bool(z) for z in x), max(abs(z) for z in x)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", type=Path, default=DEFAULT_BASE)
    parser.add_argument("parameters", nargs="*", type=int, default=[41, 137, 257, 313, 353, 457, 761])
    args = parser.parse_args()
    base = args.base
    tables = relation_tables((base / "genN.py").read_text())
    print("n,edges,nonzero_certificate_coefficients,max_abs_coefficient,status")
    for n in args.parameters:
        row = check(base, n, tables)
        print(",".join(str(z) for z in row) + ",PASS")
    print(f"PASS: {len(args.parameters)} certificate files checked; analytic and Lean implications not assessed")


if __name__ == "__main__":
    main()
