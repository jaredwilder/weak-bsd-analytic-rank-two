"""Part A for N = 3 mod 4 (N prime): E{N}Q.LFunction n = chi_N(n) * E32Q.LFunction n, ported from the CLEAN
e13kern/e13A.lean (13 -> N). The one non-token change: (13/p) = (p/13) for every odd p (13 = 1 mod 4) is false
for N = 3 mod 4 at p = 3 mod 4, so the count twist splits on p mod 4: p = 1 mod 4 uses reciprocity, p = 3 mod 4
uses card_affine_E32 (a_p(32a) = 0, both sides vanish).
Usage: python gen_A.py N"""
import re
import sys

N = int(sys.argv[1])
assert N % 4 == 3
here = sys.path[0]
src = open(here + "/../../e13kern/e13A.lean", encoding="utf-8").read()

# 1) drop chi13_reciprocity (false for N = 3 mod 4)
a = src.index("theorem chi13_reciprocity")
b = src.index("section E13redAll")
src = src[:a] + src[b:]

# 2) count twist: replace the proof body
old_tail = """  have ht := affine_count_twist p hp2 (13 : ZMod p) h13ne
  rw [← chi13_reciprocity p hp2 hp13]
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  rw [hfil]
  push_cast
  linear_combination -ht"""
assert old_tail in src
new_tail = """  have ht := affine_count_twist p hp2 (13 : ZMod p) h13ne
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  rw [hfil]
  push_cast
  have hodd : p % 4 = 1 ∨ p % 4 = 3 := by
    have := hp.eq_one_or_self_of_dvd 2
    rcases Nat.even_or_odd p with he | ho
    · exact absurd ((Nat.Prime.even_iff hp).1 he) hp2
    · omega
  rcases hodd with h1 | h3
  · have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 13) h1 (by norm_num)
    unfold legendreSym at hrec
    have e1 : (((13 : ℕ) : ℤ) : ZMod p) = (13 : ZMod p) := by push_cast; rfl
    have e2 : (((p : ℕ) : ℤ) : ZMod 13) = ((p : ℕ) : ZMod 13) := by push_cast; rfl
    rw [e1, e2] at hrec
    have hχ : quadraticChar (ZMod p) (13 : ZMod p) = χ13 p := by
      change quadraticChar (ZMod p) (13 : ZMod p) = quadraticChar (ZMod 13) ((p : ℕ) : ZMod 13)
      exact hrec.symm
    rw [← hχ]
    linear_combination -ht
  · have h0 := card_affine_E32 p h3
    rw [← hfil] at ht ⊢
    rw [h0] at ht ⊢
    have : ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-13 ^ 2) * xy.1).card : ℤ) = p := by
      linear_combination ht
    push_cast at this ⊢
    linear_combination -this"""
src = src.replace(old_tail, new_tail)

NUM = {"13": str(N), "169": str(N * N), "507": str(3 * N * N), "8112": str(48 * N * N),
       "4826809": str(N ** 6), "308915776": str(64 * N ** 6)}


def tok(m):
    s = m.group(0)
    if s.isdigit():
        return NUM.get(s, s)
    if "32" in s or s == "E13Base":
        return s
    s = s.replace("thirteen", "n" + str(N))
    s = s.replace("169", "\x01").replace("13", str(N)).replace("\x01", str(N * N))
    return s


src = re.sub(r"[A-Za-zα-ωΑ-Ωχ_][A-Za-z_0-9α-ωΑ-Ωχ'₀-₉]*|\d+", tok, src)
src = src.replace("import E13Base", "import E13Base")
src += f"\n#print axioms E{N}T.E{N}_coeff_match_final\n#print axioms E{N}T.E{N}_abs_le_sq\n"
open(f"{here}/E{N}A.lean", "w", encoding="utf-8", newline="\n").write(src)
print("wrote", f"E{N}A.lean", src.count("\n"))
