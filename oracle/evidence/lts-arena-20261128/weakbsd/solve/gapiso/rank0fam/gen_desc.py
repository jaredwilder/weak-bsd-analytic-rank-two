"""Rank-0 2-descent for y^2 = x^3 - N^2 x, N prime = 3 mod 8, ported from the CLEAN E13 descent
(descn/e13d.lean, |E/2E| <= 15) by token replacement 13 -> N, with the conic cut replaced by a
mod-N infinite descent for a^2 - 2b^2 = N c^2 and a^2 + b^2 = N c^2 (2 and -1 are non-residues
mod N), 12 class kills (conic_cut.py), and S = the 4 torsion classes, so |E/2E| <= 4.
Usage: python gen_desc.py N out.lean"""
import re
import sys

N = int(sys.argv[1]); out = sys.argv[2]
assert N % 8 == 3
here = sys.path[0]
src = open(here + "/../../descn/e13d.lean", encoding="utf-8").read()

a = src.index("/-! COWBOY R4")
b = src.index("/- COWBOY R13")
src = src[:a] + "@@NT@@\n\n" + src[b:]
s0 = src.index("noncomputable def S : Finset (Q2 × Q2) :=")
s1 = src.index("theorem div169")
src = src[:s0] + "@@S@@\n\n" + src[s1:]
r0 = src.index("  rcases div169 g1 hg1 with")
r1 = src.index("end E13D", r0)
src = src[:r0] + "@@CASES@@\n\n" + src[r1:]

NUM = {"13": str(N), "169": str(N * N), "338": str(2 * N * N), "26": str(2 * N), "52": str(4 * N), "15": "4"}


def tok(m):
    s = m.group(0)
    if s.isdigit():
        return NUM.get(s, s)
    if re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*", s):
        s = s.replace("bound15", "bound4")
        s = s.replace("338", "\x02").replace("169", "\x01").replace("13", str(N))
        return s.replace("\x01", str(N * N)).replace("\x02", str(2 * N * N))
    return s


src = re.sub(r"[A-Za-z_][A-Za-z_0-9']*|\d+", tok, src)

n, n2, m2 = N, N * N, 2 * N * N
NT = f"""/-! rank0fam: the class cut for N = {N} = 3 mod 8. Both a^2 - 2b^2 = N c^2 and a^2 + b^2 = N c^2 have
only the zero rational solution (mod-N infinite descent: 2 and -1 are non-residues mod N). -/

set_option maxRecDepth 400000 in
theorem key2 : ∀ a b : ZMod {n}, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by decide
set_option maxRecDepth 400000 in
theorem keym : ∀ a b : ZMod {n}, a ^ 2 = -1 * b ^ 2 → a = 0 ∧ b = 0 := by decide

theorem nt_int (k : ℤ) (key : ∀ a b : ZMod {n}, a ^ 2 = (k : ZMod {n}) * b ^ 2 → a = 0 ∧ b = 0) :
    ∀ (m : ℕ) (U V W : ℤ), U.natAbs + V.natAbs + W.natAbs = m → U ^ 2 - k * V ^ 2 = {n} * W ^ 2 →
      U = 0 ∧ V = 0 ∧ W = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro U V W hm h
    have hz : ((U : ZMod {n})) ^ 2 = (k : ZMod {n}) * ((V : ZMod {n})) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ZMod {n})) h
      push_cast at this
      rw [show (({n} : ZMod {n})) = 0 from rfl] at this
      simpa [sub_eq_zero] using this
    obtain ⟨hU, hV⟩ := key _ _ hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hU hV
    obtain ⟨U1, rfl⟩ := hU
    obtain ⟨V1, rfl⟩ := hV
    have h2 : W ^ 2 = {n} * (U1 ^ 2 - k * V1 ^ 2) := by
      have h' : ({n} : ℤ) * W ^ 2 = {n} * ({n} * (U1 ^ 2 - k * V1 ^ 2)) := by
        push_cast at h; linear_combination -h
      exact mul_left_cancel₀ (by norm_num) h'
    have hNW : ({n} : ℤ) ∣ W := by
      have : ({n} : ℤ) ∣ W ^ 2 := ⟨_, h2⟩
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨W1, rfl⟩ := hNW
    have h3 : U1 ^ 2 - k * V1 ^ 2 = {n} * W1 ^ 2 := by
      have h' : ({n} : ℤ) * (U1 ^ 2 - k * V1 ^ 2) = {n} * ({n} * W1 ^ 2) := by linear_combination -h2
      exact mul_left_cancel₀ (by norm_num) h'
    by_cases h0 : U1 = 0 ∧ V1 = 0 ∧ W1 = 0
    · obtain ⟨a0, b0, c0⟩ := h0
      subst a0 b0 c0; simp
    · exfalso
      have hpos : 0 < U1.natAbs + V1.natAbs + W1.natAbs := by
        by_contra hc
        apply h0
        refine ⟨?_, ?_, ?_⟩ <;> omega
      have hlt : U1.natAbs + V1.natAbs + W1.natAbs < m := by
        rw [← hm]; simp only [Int.natAbs_mul]; norm_num; omega
      exact h0 (ih _ hlt U1 V1 W1 rfl h3)

theorem nt_rat (k : ℤ) (key : ∀ a b : ZMod {n}, a ^ 2 = (k : ZMod {n}) * b ^ 2 → a = 0 ∧ b = 0)
    (a b c : ℚ) (h : a ^ 2 - k * b ^ 2 = {n} * c ^ 2) : a = 0 ∧ b = 0 ∧ c = 0 := by
  set D : ℤ := (a.den : ℤ) * b.den * c.den with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD]; push_cast
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast a.den_nz) (by exact_mod_cast b.den_nz))
      (by exact_mod_cast c.den_nz)
  have ha : a * D = (a.num * (b.den * c.den) : ℤ) := by
    rw [hD]; push_cast
    rw [show a * (↑a.den * ↑b.den * ↑c.den) = (a * a.den) * (b.den * c.den) by ring, Rat.mul_den_eq_num]
  have hb : b * D = (b.num * (a.den * c.den) : ℤ) := by
    rw [hD]; push_cast
    rw [show b * (↑a.den * ↑b.den * ↑c.den) = (b * b.den) * (a.den * c.den) by ring, Rat.mul_den_eq_num]
  have hc : c * D = (c.num * (a.den * b.den) : ℤ) := by
    rw [hD]; push_cast
    rw [show c * (↑a.den * ↑b.den * ↑c.den) = (c * c.den) * (a.den * b.den) by ring, Rat.mul_den_eq_num]
  have key' : ((a.num * (b.den * c.den) : ℤ) : ℚ) ^ 2 - (k : ℚ) * ((b.num * (a.den * c.den) : ℤ) : ℚ) ^ 2 =
      {n} * ((c.num * (a.den * b.den) : ℤ) : ℚ) ^ 2 := by
    rw [← ha, ← hb, ← hc]; linear_combination (D : ℚ) ^ 2 * h
  have keyZ : (a.num * (b.den * c.den)) ^ 2 - k * (b.num * (a.den * c.den)) ^ 2 =
      {n} * (c.num * (a.den * b.den)) ^ 2 := by exact_mod_cast key'
  obtain ⟨h1, h2, h3⟩ := nt_int k key _ _ _ _ rfl keyZ
  refine ⟨?_, ?_, ?_⟩
  · have : a * D = 0 := by rw [ha, h1]; simp
    exact (mul_eq_zero.1 this).resolve_right hD0
  · have : b * D = 0 := by rw [hb, h2]; simp
    exact (mul_eq_zero.1 this).resolve_right hD0
  · have : c * D = 0 := by rw [hc, h3]; simp
    exact (mul_eq_zero.1 this).resolve_right hD0

theorem NT2 (a b c : ℚ) (h : a ^ 2 - 2 * b ^ 2 = {n} * c ^ 2) : a = 0 ∧ b = 0 ∧ c = 0 :=
  nt_rat 2 (by exact_mod_cast key2) a b c (by exact_mod_cast h)

theorem NT1 (a b c : ℚ) (h : a ^ 2 + b ^ 2 = {n} * c ^ 2) : a = 0 ∧ b = 0 ∧ c = 0 :=
  nt_rat (-1) (by intro u v huv; exact keym u v (by simpa using huv)) a b c (by push_cast; linear_combination h)

/-- x + N carries the product class: x + N = c1 c2 r3^2 with r3 = y / (c1 c2 r1 r2). -/
theorem third_class (x y r1 r2 c1 c2 : ℚ) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - {n2} * x) (h1 : x = c1 * r1 ^ 2) (h2 : x - {n} = c2 * r2 ^ 2) :
    x + {n} = c1 * c2 * (y / (c1 * c2 * r1 * r2)) ^ 2 := by
  have hxx : x * (x - {n}) = c1 * c2 * r1 ^ 2 * r2 ^ 2 := by rw [h2, h1]; ring
  have hy2 : y ^ 2 = (c1 * c2 * r1 ^ 2 * r2 ^ 2) * (x + {n}) := by rw [← hxx]; linear_combination he
  have hD' : c1 * c2 * r1 * r2 ≠ 0 := by simp [hc1, hc2, hr1, hr2]
  rw [div_pow, mul_div_assoc', eq_comm, div_eq_iff (pow_ne_zero 2 hD')]
  linear_combination (c1 * c2) * hy2
"""

# (c1, c2, which conic, target (a, b, c) for NT2/NT1, lambda (coefficient of the conic), uses r3)
K = [
    ((1, 2), "C1", "NT2", ("r1", "r2", "1"), "1"),
    ((1, n), "C1", "NT1", ("r2", "1", f"r1 / {n}"), f"(-1 / {n})"),
    ((-1, -2), "C1", "NT2", ("r1 + 2 * r2", "r1 + r2", "1"), "1"),
    ((-1, -2 * n), "C1", "NT2", ("1 + 2 * r2", "1 + r2", f"r1 / {n}"), f"(1 / {n})"),
    ((-n, -1), "C1", "NT1", ("r1", "1", f"r2 / {n}"), f"(-1 / {n})"),
    ((-n, -2), "C1", "NT1", ("1 + r1", "1 - r1", f"2 * r2 / {n}"), f"(-2 / {n})"),
    ((1, 2 * n), "C2", "NT2", ("1 + 2 * r3", "1 + r3", f"r1 / {n}"), f"(1 / {n})"),
    ((n, 1), "C3", "NT2", ("r3", "1", f"r2 / {n}"), f"(1 / {n})"),
    ((n, n), "C2", "NT1", ("r1", "1", "r3"), f"(-1 / {n})"),
    ((n, 2 * n), "C2", "NT1", ("1 + r1", "1 - r1", "2 * r3"), f"(-2 / {n})"),
    ((-1, -1), "C2", "NT1", ("r3", "r1", "1"), "1"),
    ((-n, -n), "C3", "NT2", ("r2 + 2", "r2 + 1", "r3"), f"(-1 / {n})"),
]


def L(v):
    return f"({v})" if v < 0 else str(v)


def kname(c1, c2):
    f = lambda v: ("m" if v < 0 else "") + str(abs(v))
    return f"kill_{f(c1)}_{f(c2)}"


KL = []
for (c1, c2), con, nt, (ta, tb, tc), lam in K:
    g3 = c1 * c2
    hdr = (f"theorem {kname(c1, c2)} (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)\n"
           f"    (he : y ^ 2 = x ^ 3 - {n2} * x) (h1 : x = {L(c1)} * r1 ^ 2) (h2 : x - {n} = {L(c2)} * r2 ^ 2) : False := by\n")
    body = ""
    if con == "C1":
        body += f"  have hc : {L(c1)} * r1 ^ 2 - {L(c2)} * r2 ^ 2 = {n} := by linarith\n"
    else:
        body += (f"  have h3 := third_class x y r1 r2 {L(c1)} {L(c2)} hr1 hr2 (by norm_num) (by norm_num) he h1 h2\n"
                 f"  set r3 := y / ({L(c1)} * {L(c2)} * r1 * r2)\n")
        if con == "C2":
            body += f"  have hc : {L(c1)} * {L(c2)} * r3 ^ 2 - {L(c1)} * r1 ^ 2 = {n} := by linarith\n"
        else:
            body += f"  have hc : {L(c1)} * {L(c2)} * r3 ^ 2 - {L(c2)} * r2 ^ 2 = {2 * n} := by linarith\n"
    if nt == "NT2":
        eq = f"({ta}) ^ 2 - 2 * ({tb}) ^ 2 = {n} * ({tc}) ^ 2"
    else:
        eq = f"({ta}) ^ 2 + ({tb}) ^ 2 = {n} * ({tc}) ^ 2"
    body += (f"  obtain ⟨ha, hb, hcz⟩ := {nt} ({ta}) ({tb}) ({tc}) (by linear_combination {lam} * hc)\n"
             f"  first | linarith | norm_num at ha hb hcz\n")
    KL.append(hdr + body)

NT += "\n" + "\n".join(KL)

S = f"""noncomputable def S : Finset (Q2 × Q2) :=
  [(sq 1, sq 1), (sq {n}, sq 2), (sq (-1), sq (-{n})), (sq (-{n}), sq (-{2 * n}))].toFinset

theorem S_card : S.card ≤ 4 := by
  unfold S; exact (List.toFinset_card_le _).trans (by simp)"""

d1 = [1, -1, n, -n, n2, -n2]
d2 = [1, -1, 2, -2, n, -n, 2 * n, -2 * n, n2, -n2, m2, -m2]
TORS = {(1, 1), (n, 2), (-1, -n), (-n, -2 * n)}
KD = {c: kname(*c) for c, *_ in K}


def core(g):
    s = 1
    while g % (n * n) == 0:
        g //= n * n; s *= n
    return g, s


lines = ["  rcases div%d g1 hg1 with rfl | rfl | rfl | rfl | rfl | rfl" % n2]
for g1 in d1:
    lines.append("  · rcases div%d g2 hg2 with " % m2 + " | ".join(["rfl"] * 12))
    for g2 in d2:
        c1, s1 = core(g1); c2, s2 = core(g2)
        t = "push_cast at hx1 hx2 ⊢; "
        if g1 > 0 and g2 < 0:
            t += "exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith"
        elif g1 < 0 and g2 > 0:
            t += "exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith"
        elif (c1, c2) in TORS:
            t += f"simp only [sq{n2}, sqm{n2}, sq{m2}, sqm{m2}, S]; simp"
        else:
            t += (f"exact ({KD[(c1, c2)]} x y ({s1} * r1) ({s2} * r2) hy (mul_ne_zero (by norm_num) hr1) "
                  f"(mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim")
        lines.append("    · " + t)
CASES = "\n".join(lines)

src = src.replace("@@NT@@", NT).replace("@@S@@", S).replace("@@CASES@@", CASES)
src = src.replace("set_option maxHeartbeats 4000000 in\ntheorem image_generic",
                  "set_option maxHeartbeats 16000000 in\ntheorem image_generic")
for d in (n2, m2):  # interval_cases over |g| <= 2N^2 grows with N (descn: e37d timed out at 200000)
    old = f"\ntheorem div{d} "
    assert src.count(old) == 1
    src = src.replace(old, f"\nset_option maxHeartbeats 40000000 in\ntheorem div{d} ")
assert "no_rat_conic" not in src, "stale conic reference"
open(out, "w", encoding="utf-8", newline="\n").write(src)
print("wrote", out, "lines", src.count("\n"))
