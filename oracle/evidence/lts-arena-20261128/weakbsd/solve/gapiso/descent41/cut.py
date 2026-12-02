import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 16
sq = sorted({x * x % N for x in range(N)})
odd = sorted({(2 * t + 1) ** 2 % N for t in range(N)})
def key(d1, d2):
    for a in sq:
        for b in sq:
            for c in sq:
                for k in sq:
                    if not (a in odd or c in odd):
                        continue
                    if (d1 * a - d2 * b - 41 * c) % N == 0 and (d1 * d2 * (d1 * a + 41 * c) - k) % N == 0:
                        return False
    return True
D = [1, -1, 2, -2, 41, -41, 82, -82]
for d1 in D:
    for d2 in D:
        if (d1 > 0) != (d2 > 0):
            continue
        print(d1, d2, key(d1, d2))
