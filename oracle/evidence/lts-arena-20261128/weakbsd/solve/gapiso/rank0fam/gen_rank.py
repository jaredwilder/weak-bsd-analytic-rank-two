"""E{N}Rank.lean: rank 0 for y^2 = x^3 - N^2 x from E{N}Desc.lean (|E/2E| <= 4) + E13Base (Mordell-Weil,
B1 two-power bound) + the family 2-torsion (4 points; En_two_torsion copied verbatim from e13close.lean).
Usage: python gen_rank.py N"""
import sys

N = int(sys.argv[1])
here = sys.path[0]
desc = open(f"{here}/E{N}Desc.lean", encoding="utf-8").read()
assert desc.startswith("import Mathlib\n")
desc = desc[len("import Mathlib\n"):]
desc = desc.replace(f"#print axioms E{N}_descent_bound4\n", "")
cl = open(f"{here}/../../e13close/e13close.lean", encoding="utf-8").read()
a = cl.index("theorem En_two_torsion")
b = cl.index("section EnRSec", a)
tors = cl[a:b].rstrip() + "\n"
Q = N * N
out = f"""import E13Base

namespace R0F{N}
{desc}
{tors}
/-- **RANK ZERO for y² = x³ − {Q}x**: Mordell-Weil + four rational 2-torsion points + |E/2E| ≤ 4. -/
theorem E{N}_rank_zero : Module.finrank ℤ (⟨0, 0, 0, -{Q}, 0⟩ : WeierstrassCurve ℚ).toAffine.Point = 0 := by
  haveI : Module.Finite ℤ (⟨0, 0, 0, -{Q}, 0⟩ : WeierstrassCurve ℚ).toAffine.Point := mordell_weil_Q _
  obtain ⟨T2, hc, ht⟩ := En_two_torsion (⟨0, 0, 0, -{Q}, 0⟩ : WeierstrassCurve ℚ) {N} (by norm_num) (by norm_num)
  have h1 := B1.two_pow_finrank_mul_card_le _ T2 ht
  rw [hc] at h1
  have h2 := h1.trans E{N}_descent_bound4
  by_contra hr
  have : 2 ^ 1 ≤ 2 ^ Module.finrank ℤ (⟨0, 0, 0, -{Q}, 0⟩ : WeierstrassCurve ℚ).toAffine.Point :=
    Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr hr)
  omega

end R0F{N}

#print axioms R0F{N}.E{N}_rank_zero
"""
open(f"{here}/E{N}Rank.lean", "w", encoding="utf-8", newline="\n").write(out)
print("wrote", f"E{N}Rank.lean", out.count("\n"))
