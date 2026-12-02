"""gen.py: write headn_part.lean = core.part + per-n certificate blocks (n=29, 37). Exact rational checks."""
import math, sys
from fractions import Fraction as F
sys.path.insert(0, '.')
L2u = F(6931471808, 10**10); L2l = F(6931471803, 10**10)

def hc(m):
    s = 0; r = math.isqrt(m)
    for a in range(-r, r + 1):
        for b in range(-r, r + 1):
            if a*a + b*b == m and a % 2 == 1 and b % 2 == 0 and (a + b) % 4 == 1:
                s += a
    return s

def jac(m, n):
    r = m % n
    return 0 if r == 0 else (1 if pow(r, (n-1)//2, n) == 1 else -1)

def q(u): return 1/(1+u+u*u/2)
def ubx(u, j): return q(u)*((j*L2u - 1 + F(1, 2**j))/u + F(3, 2)/(2**j*u*u))
def lbx(v, j): return j*L2l*(1 - v*2**j/8)**8/v
def up(x, d=10**6): return F(math.ceil(x*d), d)
def dn(x, d=10**6): return F(math.floor(x*d), d)
def fr(x): return f"({x.numerator} / {x.denominator} : ℝ)" if x.denominator != 1 else f"({x.numerator} : ℝ)"
def frq(x): return f"({x.numerator} / {x.denominator} : ℚ)" if x.denominator != 1 else f"({x.numerator} : ℚ)"

CFG = [dict(n=29, K=260, lo=6, c0=F(383, 10000), c1=F(3831, 100000), s0=F(164048, 1000), s1=F(164049, 1000), c0t=F(38, 1000)),
       dict(n=37, K=300, lo=22, c0=F(3001, 100000), c1=F(3002, 100000), s0=F(209303, 1000), s1=F(209304, 1000), c0t=F(3, 100))]

def block(cfg):
    n, K, lo, c0, c1, c0t = cfg['n'], cfg['K'], cfg['lo'], cfg['c0'], cfg['c1'], cfg['c0t']
    M = 32*n*n
    assert cfg['s0']**2 <= M <= cfg['s1']**2
    c = math.pi/(2*math.sqrt(2)*n); assert c0 < c < c1 and c0t <= c0
    tab = [jac(r, n) for r in range(n)]
    terms = [(m, jac(m, n)*hc(m)) for m in range(1, K+1)]
    U = []; L = []
    for m, a in terms:
        u = m*c0; v = m*c1
        if a < 0:
            j = min(range(0, 12), key=lambda j: ubx(u, j)); U.append((m, a, j, up(ubx(u, j))))
        elif a > 0 and v*2 < 8:
            best = max((lbx(v, j), j) for j in range(1, 12) if v*2**j <= 8)
            if best[0] > F(5, 100): L.append((m, a, best[1], dn(best[0])))
    spec = sorted(U + L)
    Ssum = sum(a*B for m, a, j, B in spec)
    qq = q(c0t); T = 4/c0t**2*qq**(K+1)/(1-qq)
    print(f"n={n} K={K} lo={lo} head_lb={float(Ssum):.4f} T={float(T):.4f} U={len(U)} L={len(L)}", flush=True)
    assert T < lo <= Ssum
    W = f"(⟨0, 0, 0, -({n} ^ 2), 0⟩ : WeierstrassCurve ℚ)"
    cexp = f"(2 * Real.pi / Real.sqrt {M})"
    o = []
    o.append(f"\nnamespace HeadN\n\n/-! ### E{n}: y² = x³ − {n*n}x, M = {M}, K = {K}, lo = {lo} -/\n")
    o.append(f"def chiT{n} : List ℤ := [{', '.join(str(t) for t in tab)}]\n")
    o.append(f"def chi{n} (m : ℕ) : ℤ := chiT{n}.getD (m % {n}) 0\n")
    o.append(f"def cF{n} (m : ℕ) : ℤ := chi{n} m * hcF m (Nat.sqrt m)\n")
    o.append(f"""theorem jac{n} (m : ℕ) : jacobiSym (m : ℤ) {n} = chi{n} m := by
  rw [jacobiSym.mod_left]
  have e : ((m : ℤ) % (({n} : ℕ) : ℤ)) = ((m % {n} : ℕ) : ℤ) := by omega
  have e2 : chi{n} m = chi{n} (m % {n}) := by simp only [chi{n}, Nat.mod_mod]
  rw [e, e2]
  have hr := Nat.mod_lt m (by norm_num : {n} > 0)
  generalize m % {n} = r at hr ⊢
  interval_cases r <;> norm_num [chi{n}, chiT{n}]
""")
    o.append(f"""theorem aval{n} (m : ℕ) (hm : m ≠ 0) : {W}.LFunction m = cF{n} m := by
  have hW : {W} = ⟨0, 0, 0, -((({n} : ℕ) : ℚ) ^ 2), 0⟩ := by norm_num
  rw [hW, EnT.En_coeff_match {n} (by norm_num) (by norm_num) m hm, E32_LFunction_eq_hc, jac{n}, hc_fast]
  rfl
""")
    vals = " ∧ ".join(f"cF{n} {m} = {a}" for m, a, j, B in spec)
    o.append(f"theorem cv{n} : {vals} := by\n  decide +kernel\n")
    ums = [m for m, a, j, B in U]
    disj = " ∨ ".join(f"m = {m}" for m in ums)
    o.append(f"theorem cn{n}0 : ∀ m < {K+1}, ({disj}) ∨ 0 ≤ cF{n} m := by\n  decide +kernel\n")
    hyps = " → ".join(f"m ≠ {m}" for m in ums)
    names = " ".join(f"h{i}" for i in range(len(ums)))
    o.append(f"theorem cn{n} : ∀ m < {K+1}, {hyps} → 0 ≤ cF{n} m := by\n  intro m hm {names}\n  rcases cn{n}0 m hm with h | h\n  · omega\n  · exact h\n")
    ite = "".join(f"if k = {m-1} then {frq(a*B)} else " for m, a, j, B in spec)
    o.append(f"def Lq{n} (k : ℕ) : ℚ := {ite}0\n")
    o.append(f"theorem Lsum{n} : ∑ k ∈ Finset.range {K}, Lq{n} k = {frq(Ssum)} := by\n  decide +kernel\n")
    # head
    h = []
    h.append(f"""theorem head{n} (c : ℝ) (hc1 : {fr(c0)} ≤ c) (hc2 : c ≤ {fr(c1)}) :
    ({lo} : ℝ) ≤ ∑ k ∈ Finset.range {K}, (({W}.LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => (({W}.LFunction (k + 1) : ℤ) : ℝ) with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have ha : ∀ k, a k = (cF{n} (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval{n} (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨{', '.join(f'v{m}' for m, a, j, B in spec)}⟩ := cv{n}
  have Wb : ∀ k j : ℕ, w k ≤ (1 / (1 + ((k : ℝ) + 1) * {fr(c0)} + (((k : ℝ) + 1) * {fr(c0)}) ^ 2 / 2)) *
      (((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (((k : ℝ) + 1) * {fr(c0)}) +
        (3 / 2) / (2 ^ j * (((k : ℝ) + 1) * {fr(c0)}) ^ 2)) := by
    intro k j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact wU (c * (k + 1)) (((k : ℝ) + 1) * {fr(c0)}) j (by positivity) (by nlinarith)
  have Lb : ∀ k j : ℕ, ((k : ℝ) + 1) * {fr(c1)} * 2 ^ j ≤ 8 →
      (j : ℝ) * (6931471803 / 10 ^ 10) * (1 - ((k : ℝ) + 1) * {fr(c1)} * 2 ^ j / 8) ^ 8 / (((k : ℝ) + 1) * {fr(c1)}) ≤ w k := by
    intro k j h8
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact wL (c * (k + 1)) (((k : ℝ) + 1) * {fr(c1)}) j (by positivity) (by nlinarith) h8
""")
    for m, a, j, B in spec:
        k = m-1
        if a < 0:
            h.append(f"  have W{k} : w {k} ≤ {fr(B)} := le_trans (Wb {k} {j}) (by norm_num)\n")
        else:
            h.append(f"  have W{k} : {fr(B)} ≤ w {k} := le_trans (by norm_num) (Lb {k} {j} (by norm_num))\n")
    h.append(f"  have hterm : ∀ k ∈ Finset.range {K}, ((Lq{n} k : ℚ) : ℝ) ≤ a k * w k := by\n    intro k hk\n    have hkK : k < {K} := Finset.mem_range.mp hk\n")
    for m, a, j, B in spec:
        k = m-1
        h.append(f"    by_cases e{k} : k = {k}\n    · subst e{k}; rw [ha, v{m}]; norm_num [Lq{n}] <;> linarith [W{k}]\n")
    es = ", ".join(f"e{m-1}" for m, a, j, B in spec)
    h.append(f"    have eL : Lq{n} k = 0 := by simp [Lq{n}, {es}]\n")
    h.append(f"    rw [eL]; push_cast\n    refine mul_nonneg ?_ (hw0 k)\n    rw [ha]\n")
    omegas = " ".join("(by omega)" for _ in ums)
    h.append(f"    exact_mod_cast cn{n} (k + 1) (by omega) {omegas}\n")
    h.append(f"""  have hs : ∑ k ∈ Finset.range {K}, ((Lq{n} k : ℚ) : ℝ) = (({frq(Ssum)} : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, Lsum{n}]
  have hS : ((({frq(Ssum)} : ℚ) : ℝ)) = {fr(Ssum)} := by norm_num
  have := Finset.sum_le_sum hterm
  rw [hs, hS] at this
  show ({lo} : ℝ) ≤ ∑ k ∈ Finset.range {K}, a k * w k
  linarith
""")
    o.append("".join(h))
    fa = next(d for d in range(2, K + 1) if (K + 1) % d == 0 and (K + 1) // d < 200); fb = (K + 1) // fa
    o.append(f"""theorem tail{n} (c : ℝ) (h : {fr(c0t)} ≤ c) :
    (4 / c ^ 2) * Real.exp (-c) ^ ({K} + 1) * (1 - Real.exp (-c))⁻¹ < {lo} :=
  lt_of_le_of_lt (tail_num c {fr(c0t)} {K} (by norm_num) h)
    (by rw [show ({K} + 1 : ℕ) = {fa} * {fb} from rfl, pow_mul]; norm_num)

theorem cb{n} : {fr(c0)} ≤ {cexp} ∧ {cexp} ≤ {fr(c1)} := by
  have hs1 : {fr(cfg['s0'])} ≤ Real.sqrt {M} := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt {M} ≤ {fr(cfg['s1'])} := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt {M} := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

end HeadN

open HeadN in
/-- E{n} HEAD CERTIFICATE (closed-form tail form): K = {K}, lo = {lo}; c = 2π/√{M}. -/
theorem E{n}_head :
    ∃ (K : ℕ) (lo : ℝ),
      lo ≤ ∑ k ∈ Finset.range K, (({W}.LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-({cexp} * (k + 1) * t)) ∧
      (4 / {cexp} ^ 2) * Real.exp (-{cexp}) ^ (K + 1) * (1 - Real.exp (-{cexp}))⁻¹ < lo := by
  obtain ⟨h1, h2⟩ := cb{n}
  exact ⟨{K}, {lo}, head{n} _ h1 h2, tail{n} _ (by linarith)⟩

#print axioms E{n}_head
""")
    return "".join(o)

core = open('core.part', encoding='utf-8').read()
body = core + "".join(block(c) for c in CFG)
open('headn_part.lean', 'w', encoding='utf-8', newline='\n').write(body)
open('headn_dev.lean', 'w', encoding='utf-8', newline='\n').write("import EnT\n" + body)
print("wrote", len(body), "chars")
