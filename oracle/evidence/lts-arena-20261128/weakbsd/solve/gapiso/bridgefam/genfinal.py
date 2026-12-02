"""genfinal.py p K LO: write E{p}Final.lean = port of gapiso/E41Final6.lean (E41 weak BSD, CLEAN) to y^2 = x^3 - p^2 x.
Rank part replaced by rankfam R2n{p}.rank_eq_two (import E{p}Close); bridge by E{p}Bridge (bridgefam);
chi_p Birch pieces ported from link41/tail.part into namespace L41 (names chi{p}, birch_on_rays{p}, ...);
Farey certificate from fareylink EFareyLink_{p}. Shared parts verbatim."""
import re, sys
HERE = __file__.rsplit('\\', 1)[0].rsplit('/', 1)[0] if ('\\' in __file__ or '/' in __file__) else '.'
G = HERE + '/../'
p = int(sys.argv[1]); K = int(sys.argv[2]); LO = int(sys.argv[3]); P = str(p)
M = 2*(4*p)**2
T = open(G + 'E41Final6.lean', encoding='utf-8').read()
tail = open(G + 'link41/tail.part', encoding='utf-8').read()

def std41(s):  # standalone 41 -> p (not inside identifiers like EnT41, L41, B41)
    return re.sub(r'(?<![A-Za-z0-9_])41(?![0-9])', P, s)

# smallest quadratic nonresidue mod p
q = next(a for a in range(2, p) if pow(a, (p-1)//2, p) == p-1)

# ---- header + rank cut ----
i_r1 = T.index('namespace R2n41')
i_r2 = T.index('namespace R2A')
i_r3 = T.index('namespace R2n41', i_r2)
i_r4 = T.index('open Finset\n\nnamespace JTP')
head = f"""import EFareyLink_{P}
import Link41B
import E{P}Bridge
import E{P}Close
import FormalConjectures.Millennium.BSD

open Complex

"""
same = f"""theorem E{P}_same_curve : (EnT41.EnQ {P}).toAffine = R2n{P}.E := by
  simp [R2n{P}.Wn, EnT41.EnQ]


"""
assert T[:i_r1].startswith('import E41FareyLink')
mid1 = T[i_r2:i_r3]          # R2A + ExactZero (shared)

# ---- link section ----
i_l1 = T.index('/-! link41 / Link41 (Claude')
i_l2 = T.index('end B41\n', i_l1) + len('end B41\n')
pre_link = T[i_r4:i_l1]      # JTP .. CoeffBridge (shared)
link = T[i_l1:i_l2]
post_link_all = T[i_l2:]
i_f = post_link_all.index('/-! ## /solve#2 step 6')
shared2 = post_link_all[:i_f]
final = post_link_all[i_f:]

# chi_p Birch block from tail.part
c0 = tail.index('/-- χ41 = the quadratic character mod 41')
c1 = tail.index('end birch')
blk = tail[c0:c1]
blk = blk.replace('chi41_three', f'chi{P}_nr').replace('(3 : ZMod 41)', f'({q} : ZMod 41)')
blk = blk.replace('jacobiSym ((3 : ℕ) : ℤ) 41', f'jacobiSym (({q} : ℕ) : ℤ) 41').replace('chi41_nat 3', f'chi41_nat {q}')
blk = blk.replace('IsUnit (3 : ZMod 41)', f'IsUnit ({q} : ZMod 41)')
for a, b in [('chi41', f'chi{P}'), ('tau_ne', f'tau_ne{P}'), ('add_shift', f'add_shift{P}'),
             ('twist_ray', f'twist_ray{P}'), ('birch_on_rays', f'birch_on_rays{P}')]:
    blk = re.sub(r'(?<![A-Za-z0-9_])' + a + r'(?![A-Za-z0-9_])', b, blk)
    blk = blk.replace(a + "'", b + "'") if a == 'add_shift' else blk
blk = re.sub(r'(?<![A-Za-z0-9_])chi41_(\w+)', lambda m: f'chi{P}_' + m.group(1), blk)
blk = std41(blk)
chiblk = f"""
/-! ### χ{P} (Legendre symbol mod {P}) Birch pieces: port of link41/tail.part (χ41) to p = {P}. -/
namespace L41

instance fact{P} : Fact (Nat.Prime {P}) := ⟨by norm_num⟩

section birch{P}
open Complex MeasureTheory Set
open scoped Real

{blk}end birch{P}

end L41

"""
# port link41_closed to p
L = link
L = L.replace('M = 53792', f'M = {M}').replace('Real.sqrt 53792', f'Real.sqrt {M}')
L = L.replace(') 300 100 (head41', f') {K} {LO} (head41')
L = L.replace('L41.chi41_nat', f'L41.chi{P}_nat').replace('L41.chi41', f'L41.chi{P}')
L = L.replace('L41.birch_on_rays', f'L41.birch_on_rays{P}')
for s in ['linkA41', 'linkG41', 'E41_bridge_link', 'E41_package_c', 'E41_abs_le_sq', 'head41', 'tail41', 'cb41',
          'E41_coeff_twist', 'E41_birch_on_rays', 'E41_period_inputs']:
    L = L.replace(s, s.replace('41', P))
L = L.replace('namespace B41', f'namespace B{P}').replace('end B41', f'end B{P}').replace('B41.', f'B{P}.')
L = L.replace('g41', f'g{P}').replace('E41', f'E{P}').replace('χ41', f'χ{P}')
L = std41(L)
assert 'L41.qser' in L and 'B41' not in L

# port final part
F = final
F = F.replace('E41FareyLink.chi41_boundary_sum_vanishes', f'E{P}FareyLink.chi{P}_boundary_sum_vanishes')
F = F.replace('E41FareyLink', f'E{P}FareyLink').replace('E41Farey.chi41', f'E{P}Farey.chi{P}')
F = F.replace('L41.chi41_apply', f'L41.chi{P}_apply').replace('L41.chi41', f'L41.chi{P}')
F = F.replace('instance fact41', f'instance fact{P}_top').replace('quadChar41_table', f'quadChar{P}_table')
F = F.replace('L41chi_eq', f'L{P}chi_eq')
F = F.replace('E41Farey.chi41 a = 0 := by decide', 'E41Farey.chi41 a = 0 := by decide +kernel')
F = F.replace('a.val ^ 20 % 41', f'a.val ^ {(p-1)//2} % 41')
F = F.replace("""  haveI : Module.Finite ℤ R2n41.E.Point := R2D41.E41_MordellWeil
  have hD : Nat.card (R2n41.E.Point ⧸ (zsmulAddGroupHom (α := R2n41.E.Point) 2).range) ≤ 16 := by
    have hsame : R2D41.E41 = R2n41.E := rfl
    convert R2D41.descent_bound <;> exact hsame.symm
""", '')
F = F.replace('(R2n41.rank_eq_two_of_descent hD)', 'R2n41.rank_eq_two')
F = F.replace('linkG41', f'linkG{P}').replace('R2n41', f'R2n{P}').replace('B41.', f'B{P}.').replace('E41_', f'E{P}_').replace('E41', f'E{P}')
F = F.replace('χ41', f'χ{P}').replace('chi41', f'chi{P}')
F = std41(F)
F = F.replace(f'E{P}Farey.chi{P} a = 0 := by decide\n', f'E{P}Farey.chi{P} a = 0 := by decide +kernel\n')
assert f'chi{P} a = 0 := by decide +kernel' in F
F = F.replace(f'R2D{P}.E{P}_MordellWeil', f'R2D{P}.E{P}_MordellWeil via R2n{P}.rank_eq_two (rankfam)')
assert 'hD' not in F
out = head + mid1 + same + pre_link + chiblk + L + shared2 + F
open(HERE + f'/E{P}Final.lean', 'w', encoding='utf-8', newline='\n').write(out)
print(f'wrote E{P}Final.lean', len(out), 'nonresidue', q)
