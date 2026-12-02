"""mkprobe.py p: split the kernel-decide declarations of E{p}Bridge.lean into Mathlib-only probe files
PrCv{p}.lean (cv), PrCn{p}.lean (cn0), PrLs{p}.lean (Lsum) for per-declaration time/memory measurement."""
import sys
p = sys.argv[1]
src = open(f'E{p}Bridge.lean', encoding='utf-8').read()
i0 = src.index('def hcF (n m : ℕ)'); i1 = src.index(f'theorem jac{p}')
defs = src[i0:i1]
defs = defs[:defs.index('theorem hc_eq_hcF')] + defs[defs.index(f'def chiT{p}'):]
def grab(start, end):
    a = src.index(start); b = src.index(end, a); return src[a:b]
parts = {'PrCv': grab(f'theorem cv{p}', f'theorem cn{p}0'),
         'PrCn': grab(f'theorem cn{p}0', f'theorem cn{p} '),
         'PrLs': grab(f'def Lq{p}', f'theorem head{p}')}
hdr = ("import Mathlib\nset_option maxRecDepth 400000\nset_option synthInstance.maxSize 1000000\n"
       "set_option synthInstance.maxHeartbeats 0\nnamespace PB\nnoncomputable section\n")
for k, body in parts.items():
    open(f'{k}{p}.lean', 'w', encoding='utf-8', newline='\n').write(hdr + defs + '\n' + body + '\nend\nend PB\n')
print('ok')
