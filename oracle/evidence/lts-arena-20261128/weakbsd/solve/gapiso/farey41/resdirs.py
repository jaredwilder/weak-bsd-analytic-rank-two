"""Group the rank-0 Farey obstruction residuals (resK*.json) by primitive direction; report support,
values, and which residue classes of n each direction serves, plus its multiplier c(n)."""
import json, glob
from math import gcd
from functools import reduce

dirs = {}
for f in sorted(glob.glob("resK*.json")):
    d = json.load(open(f))
    n, r = d["N"], d["res"]
    if not any(r):
        continue
    g = reduce(gcd, [abs(x) for x in r if x])
    s = next(x for x in r if x)
    sign = 1 if s > 0 else -1
    prim = tuple(x // g * sign for x in r)
    dirs.setdefault(prim, []).append((n, g * sign))
print("distinct primitive directions:", len(dirs))
for k, (v, ns) in enumerate(dirs.items()):
    print("dir", k, "support", [i for i, x in enumerate(v) if x], "vals", [x for x in v if x], "count", len(ns))
    print("   n mod 8:", sorted(set(n % 8 for n, _ in ns)), " n mod 16:", sorted(set(n % 16 for n, _ in ns)))
    print("   first (n, multiplier):", ns[:8])
