import math
exec(open('../headn/plan2.py', encoding='utf-8').read().split('out = {}')[0])
for n in (53, 61):
    c = math.pi/(2*math.sqrt(2)*n); c0 = math.floor(c*1e5)/1e5; c1 = c0+1e-5; c0t = math.floor(c*1e3)/1e3
    print(n, c, c0, c0t)
    terms = [(m, jac(m, n)*hc(m)) for m in range(1, 1501)]
    for K in range(200, 1501, 50):
        head = 0
        for m, a in terms[:K]:
            if a < 0: head += a*ub(m*c0)[0]
            elif a > 0 and m*c1*2 < 8:
                v = lb(m*c1)[0]
                if v > 0.05: head += a*v
        qq = q(c0t); T = 4/c0t**2*qq**(K+1)/(1-qq)
        print(n, K, round(head, 3), round(T, 3), flush=True)
        if head-T > 2: break
