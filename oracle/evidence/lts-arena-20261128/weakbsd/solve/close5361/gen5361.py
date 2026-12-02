"""gen5361.py: per-n head modules for n=53, 61 using headn/gen.py's block() verbatim. Exact rational checks (asserts)."""
import math
from fractions import Fraction as F
src = open('../headn/gen.py', encoding='utf-8').read().split("core = open")[0]
exec(src)
core = open('../headn/core.part', encoding='utf-8').read()
hdr = core.split("namespace HeadN")[0]  # set_options + open MeasureTheory Set


def cfg(n, K, lo, c0, c0t):
    M = 32*n*n
    r = math.sqrt(M)
    return dict(n=n, K=K, lo=lo, c0=c0, c1=c0 + F(1, 100000), s0=F(math.floor(r*1000), 1000),
                s1=F(math.ceil(r*1000), 1000), c0t=c0t)


CFGS = [cfg(53, 450, 60, F(2095, 100000), F(209, 10000)),
        cfg(61, 650, 8, F(1820, 100000), F(182, 10000))]
open('HNCore.lean', 'w', encoding='utf-8', newline='\n').write("import EnT\n" + core)
import re


def fix_cn(txt, n, K):
    """big disjunctions defeat Decidable synthesis: state cn0 via List membership instead."""
    m0 = re.search(rf"theorem cn{n}0 : ∀ m < {K+1}, \((.*?)\) ∨ 0 ≤ cF{n} m := by\n  decide \+kernel\n", txt)
    ums = re.findall(r"m = (\d+)", m0.group(1))
    new0 = (f"def ul{n} : List ℕ := [{', '.join(ums)}]\n"
            f"theorem cn{n}0 : ∀ m < {K+1}, m ∈ ul{n} ∨ 0 ≤ cF{n} m := by\n  decide +kernel\n")
    txt = txt[:m0.start()] + new0 + txt[m0.end():]
    old1 = f"  rcases cn{n}0 m hm with h | h\n  · omega\n  · exact h\n"
    assert old1 in txt
    new1 = (f"  rcases cn{n}0 m hm with h | h\n"
            f"  · simp only [ul{n}, List.mem_cons, List.not_mem_nil, or_false] at h; omega\n  · exact h\n")
    return txt.replace(old1, new1)


for c in CFGS:
    body = "import HNCore\n" + hdr + fix_cn(block(c), c['n'], c['K'])
    open(f"HN{c['n']}.lean", 'w', encoding='utf-8', newline='\n').write(body)
    print("wrote", c['n'], len(body))
