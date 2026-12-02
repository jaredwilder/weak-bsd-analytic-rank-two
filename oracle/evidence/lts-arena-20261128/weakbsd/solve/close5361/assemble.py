"""assemble close5361.lean from close2937.lean (shared machinery) + descn/e53d, e61d (wrapped) + n blocks."""
from fractions import Fraction as F
L = open('../close2937/close2937.lean', encoding='utf-8').read().split('\n')
assert L[0] == 'import FamHB' and L[1] == 'import HN'
assert L[262] == 'end EnRSec' and L[2354].startswith('/-! ===== CLOSE 29/37')
i29 = next(i for i, s in enumerate(L) if s == '-- n = 29')
pre = ['import FamHB', 'import HN53', 'import HN61'] + L[2:263]
mid = ['/-! ===== CLOSE 53/61: weak BSD for y² = x³ − 2809x and y² = x³ − 3721x. ===== -/',
       'section Close5361'] + L[2356:i29]
PTS = {53: (F(160669154493, 714867169), F(62585670261174060, 19113403497553)),
       61: (F(1360710469, 1852321), F(50020275760260, 2521008881))}


def desc(n):
    d = open(f'../descn/e{n}d.lean', encoding='utf-8').read().split('\n')
    assert d[0] == 'import Mathlib'
    return ['', f'namespace E{n}Desc'] + d[1:] + [f'end E{n}Desc', '']


def blk(n):
    x, y = PTS[n]
    assert y*y == x**3 - n*n*x and y != 0
    q = lambda r: f"({r.numerator} / {r.denominator})"
    return f"""
-- n = {n}

instance E{n}_isElliptic : (⟨0, 0, 0, -({n} ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem E{n}_rank_one :
    Module.finrank ℤ (⟨0, 0, 0, -({n} ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point = 1 := by
  have hv : padicValRat 2 ({n} : ℚ) = 0 := by
    rw [show ({n} : ℚ) = (({n} : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ {n} by norm_num)]
  have hns : (⟨0, 0, 0, -({n} ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular
      {q(x)} {q(y)} := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num, ?_⟩
    left; norm_num
  have hq := E{n}Desc.E{n}_descent_bound15
  rw [show (⟨0, 0, 0, -{n*n}, 0⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, -({n} ^ 2 : ℚ), 0⟩ by norm_num] at hq
  exact rank_one_family _ {n} rfl (by norm_num) hv _ _ hns (by norm_num) hq

/-- **WEAK BSD FOR y² = x³ − {n*n}x (n = {n}), unconditional.** -/
theorem E{n}_weakBSD :
    WeierstrassCurve.Affine.NumberField.WeakBSD (⟨0, 0, 0, -({n} ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine :=
  weakBSD_family {n} ⟨by norm_num, by norm_num⟩ _ (by norm_num) {32*n*n} (by norm_num) E{n}_head E{n}_rank_one
"""


out = '\n'.join(pre + desc(53) + desc(61) + mid) + blk(53) + blk(61) + """
end Close5361

#print axioms E53_head
#print axioms E61_head
#print axioms E53_rank_one
#print axioms E53_weakBSD
#print axioms E61_rank_one
#print axioms E61_weakBSD
"""
for bad in ('sorry', 'native_decide', '\naxiom '):
    assert bad not in out, bad
open('close5361.lean', 'w', encoding='utf-8', newline='\n').write(out)
print('wrote', len(out))
