"""mkprobe2.py p K: Bool-list form of the coefficient checks (one `List.all` decide) -> PrB{p}.lean."""
import sys
p = sys.argv[1]
src = open(f'PrCn{p}.lean', encoding='utf-8').read()
head = src[:src.index(f'theorem cn{p}0')]
import re
specm = [int(x) for x in re.findall(r'm = (\d+)', src[src.index(f'theorem cn{p}0'):])]
K1 = int(re.search(r'∀ m < (\d+)', src).group(1))
cvs = open(f'PrCv{p}.lean', encoding='utf-8').read()
vals = re.findall(rf'cF{p} (\d+) = (-?\d+)', cvs)
body = f"""
def specT{p} : List (ℕ × ℤ) := [{', '.join(f'({m}, {v})' for m, v in vals)}]
theorem cvB{p} : specT{p}.all (fun mv => cF{p} mv.1 == mv.2) = true := by decide +kernel
theorem cnB{p} : (List.range {K1}).all (fun m => (specT{p}.map Prod.fst).contains m || decide (0 ≤ cF{p} m)) = true := by
  decide +kernel
"""
open(f'PrB{p}.lean', 'w', encoding='utf-8', newline='\n').write(head + body + '\nend\nend PB\n')
print(len(vals), K1)
