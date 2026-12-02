"""descent41/cut.py with p as argument: prints which sign-compatible (d1,d2) survive the mod-N key.
The E41 template needs key=True exactly for d1 in {+-2, +-2p}. Usage: python cut_p.py p [N]"""
import sys
p = int(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 16
sq = sorted({x * x % N for x in range(N)})
odd = sorted({(2 * t + 1) ** 2 % N for t in range(N)})
def key(d1, d2):
    for a in sq:
        for b in sq:
            for c in sq:
                for k in sq:
                    if not (a in odd or c in odd):
                        continue
                    if (d1 * a - d2 * b - p * c) % N == 0 and (d1 * d2 * (d1 * a + p * c) - k) % N == 0:
                        return False
    return True
D = [1, -1, 2, -2, p, -p, 2 * p, -2 * p]
need = [(d1, d2) for d1 in D for d2 in D if (d1 > 0) == (d2 > 0) and d1 % 2 == 0]
bad = [(d1, d2) for (d1, d2) in need if not key(d1, d2)]
print(p, "p mod 16 =", p % 16, "uncut 2|d1 classes:", bad)
