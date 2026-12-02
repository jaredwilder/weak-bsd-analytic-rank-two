"""gen41.py: write E41Bridge.lean = B41Core.lean + gen_weights.part + the E41 numeric certificate + E41_bridge.
Exact rational checks here mirror the Lean statements (w2_U upper bounds, w2_L staircase, closed-form tail)."""
import math, sys
from fractions import Fraction as F

L2u = F(6931471808, 10**10); L2l = F(6931471803, 10**10)
n = 41; K = 300; LO = 100; J = 8
c0 = F(2709, 100000); c1 = F(271, 10000); c0t = F(27, 1000)
s0 = F(231931, 1000); s1 = F(231932, 1000)
M = 2*(4*n)**2
assert M == 53792 and s0**2 <= M <= s1**2
c = 2*math.pi/math.sqrt(M); assert c0 < c < c1 and c0t <= c0
# the Lean c-bound proof uses pi in (3.141592, 3.141593)
assert 2*F(3141592, 10**6) >= c0*s1 and 2*F(3141593, 10**6) <= c1*s0

def hc(m):
    s = 0; r = math.isqrt(m)
    for a in range(-r, r + 1):
        for b in range(-r, r + 1):
            if a*a + b*b == m and a % 2 == 1 and b % 2 == 0 and (a + b) % 4 == 1:
                s += a
    return s
def jac(m, nn):
    r = m % nn
    return 0 if r == 0 else (1 if pow(r, (nn-1)//2, nn) == 1 else -1)
def q(u): return 1/(1+u+u*u/2)
def Ub(k, j):
    u = (k+1)*c0; s = F(2)**j; A = j*L2u - 1 + F(1, 2**j)
    return q(u)*(A*A/u + 3*A/(s*u*u) + 4/(s*s*u**3))
def Lstair(k):
    v = (k+1)*c1
    assert v*2**J <= 8
    return sum(L2l**2*(2*j+1)*(1 - v*F(2)**(j+1)/8)**8 for j in range(J))/v
def up(x, d=10**6): return F(math.ceil(x*d), d)
def fr(x): return f"({x.numerator} / {x.denominator} : ℝ)" if x.denominator != 1 else f"({x.numerator} : ℝ)"
def frq(x): return f"({x.numerator} / {x.denominator} : ℚ)" if x.denominator != 1 else f"({x.numerator} : ℚ)"

tab = [jac(r, n) for r in range(n)]
a = {m: jac(m, n)*hc(m) for m in range(0, K+1)}
assert a[1] == 1
L0 = Lstair(0); W0 = F(300); assert W0 <= L0, float(L0)
neg = []
for k in range(1, K):
    if a[k+1] < 0:
        j, U = min(((j, Ub(k, j)) for j in range(0, 12)), key=lambda t: t[1])
        neg.append((k, a[k+1], j, up(U)))
Lq = {0: W0}
for k, ak, j, ub in neg: Lq[k] = ak*ub
S = sum(Lq.values())
qt = q(c0t)
T = (4/(c0t**3*(K+1)))*qt**(K+1)/(1-qt)
assert S >= LO > T, (float(S), float(T))
print("L0", float(L0), "S", float(S), "T", float(T), "nneg", len(neg))

negm = [k+1 for k, _, _, _ in neg]
out = []
out.append("""
/-! ### E41 numeric certificate: Λ''(1)/2 = ∫_(1,∞) log² t · F t ≥ 100 > 0 (head K = 300, staircase w(0) ≥ 300,
closed-form tail < 100). Coefficients a_m = (m/41)·a_m(32a) checked by `decide +kernel`. -/
set_option maxRecDepth 400000
namespace B41

def hcF (n m : ℕ) : ℤ :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

theorem sq_box (a : ℤ) (m n : ℕ) (hn : n < (m + 1) ^ 2) (h : a ^ 2 ≤ (n : ℤ)) : -(m : ℤ) ≤ a ∧ a ≤ m := by
  have hn' : (n : ℤ) < ((m : ℤ) + 1) ^ 2 := by exact_mod_cast hn
  constructor
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ -a - (m + 1) := by linarith
    have h2 : 0 ≤ -a + (m + 1) := by linarith
    nlinarith [mul_nonneg h1 h2]
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ a - (m + 1) := by linarith
    have h2 : 0 ≤ a + (m + 1) := by linarith
    nlinarith [mul_nonneg h1 h2]

theorem hc_eq_hcF (n m : ℕ) (hmn : m ≤ n) (hn : n < (m + 1) ^ 2) : hc n = hcF n m := by
  unfold hc hcF
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, hsq, rest⟩
    have ha := sq_box a m n hn (by nlinarith [sq_nonneg b])
    have hb := sq_box b m n hn (by nlinarith [sq_nonneg a])
    exact ⟨⟨ha, hb⟩, hsq, rest⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hsq, rest⟩
    have hm : (m : ℤ) ≤ n := by exact_mod_cast hmn
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hsq, rest⟩

theorem hc_fast (m : ℕ) : hc m = hcF m (Nat.sqrt m) :=
  hc_eq_hcF m (Nat.sqrt m) (Nat.sqrt_le_self m) (Nat.lt_succ_sqrt' m)
""")
out.append(f"def chiT41 : List ℤ := [{', '.join(str(x) for x in tab)}]")
out.append("def chi41 (m : ℕ) : ℤ := chiT41.getD (m % 41) 0")
out.append("def cF41 (m : ℕ) : ℤ := chi41 m * hcF m (Nat.sqrt m)")
out.append("""
theorem jac41 (m : ℕ) : jacobiSym (m : ℤ) 41 = chi41 m := by
  rw [jacobiSym.mod_left]
  have e : ((m : ℤ) % ((41 : ℕ) : ℤ)) = ((m % 41 : ℕ) : ℤ) := by omega
  have e2 : chi41 m = chi41 (m % 41) := by simp only [chi41, Nat.mod_mod]
  rw [e, e2]
  have hr := Nat.mod_lt m (by norm_num : 41 > 0)
  generalize m % 41 = r at hr ⊢
  interval_cases r <;> norm_num [chi41, chiT41]

theorem aval41 (m : ℕ) (hm : m ≠ 0) : (EnT41.EnQ 41).LFunction m = cF41 m := by
  haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  have h : (EnT41.EnQ 41).LFunction m = jacobiSym (m : ℤ) 41 * E32Q.LFunction m := by
    rw [← EnT41.χn_eq_jacobiSym 41 m]
    exact EnT41.En_coeff_match_chi 41 (by norm_num) m hm
  rw [h, E32_LFunction_eq_hc, jac41, hc_fast]
  rfl
""")
cvl = ["cF41 1 = 1"] + [f"cF41 {m} = {a[m]}" for m in negm]
out.append(f"theorem cv41 : {' ∧ '.join(cvl)} := by\n  decide +kernel")
out.append(f"theorem cn410 : ∀ m < {K+1}, ({' ∨ '.join(f'm = {m}' for m in negm)}) ∨ 0 ≤ cF41 m := by\n  decide +kernel")
hyps = ' → '.join(f'm ≠ {m}' for m in negm)
hs = ' '.join(f'h{i}' for i in range(len(negm)))
out.append(f"theorem cn41 : ∀ m < {K+1}, {hyps} → 0 ≤ cF41 m := by\n  intro m hm {hs}\n  rcases cn410 m hm with h | h\n  · omega\n  · exact h")
ite = ' else '.join([f"if k = 0 then {frq(W0)}"] + [f"if k = {k} then {frq(Lq[k])}" for k, _, _, _ in neg]) + ' else 0'
out.append(f"def Lq41 (k : ℕ) : ℚ := {ite}")
out.append(f"theorem Lsum41 : ∑ k ∈ Finset.range {K}, Lq41 k = {frq(S)} := by\n  decide +kernel")
A = "(((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ)"
h = []
h.append(f"""theorem head41 (c : ℝ) (hc1 : {fr(c0)} ≤ c) (hc2 : c ≤ {fr(c1)}) :
    ({LO} : ℝ) ≤ ∑ k ∈ Finset.range {K}, {A} *
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => {A} with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have ha : ∀ k, a k = (cF41 (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval41 (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨{', '.join(['v1'] + [f'v{m}' for m in negm])}⟩ := cv41
  have Wb : ∀ k j : ℕ, w k ≤ (1 / (1 + ((k : ℝ) + 1) * {fr(c0)} + (((k : ℝ) + 1) * {fr(c0)}) ^ 2 / 2)) *
      ((((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j)) ^ 2 / (((k : ℝ) + 1) * {fr(c0)}) +
        3 * ((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (2 ^ j * (((k : ℝ) + 1) * {fr(c0)}) ^ 2) +
        4 / ((2 ^ j) ^ 2 * (((k : ℝ) + 1) * {fr(c0)}) ^ 3)) := by
    intro k j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_U (c * (k + 1)) (((k : ℝ) + 1) * {fr(c0)}) j (by positivity) (by nlinarith)
  have Lb : (∑ j ∈ Finset.range {J}, (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) *
      (1 - (((0 : ℕ) : ℝ) + 1) * {fr(c1)} * 2 ^ (j + 1) / 8) ^ 8) / ((((0 : ℕ) : ℝ) + 1) * {fr(c1)}) ≤ w 0 :=
    w2_L (c * (((0 : ℕ) : ℝ) + 1)) ((((0 : ℕ) : ℝ) + 1) * {fr(c1)}) {J} (by positivity) (by simp; linarith)
      (by norm_num)
  have W0 : ({W0.numerator} : ℝ) ≤ w 0 := le_trans (by norm_num [Finset.sum_range_succ]) Lb""")
for k, ak, j, ub in neg:
    h.append(f"  have W{k} : w {k} ≤ {fr(ub)} := le_trans (Wb {k} {j}) (by norm_num)")
h.append(f"""  have hterm : ∀ k ∈ Finset.range {K}, ((Lq41 k : ℚ) : ℝ) ≤ a k * w k := by
    intro k hk
    have hkK : k < {K} := Finset.mem_range.mp hk
    by_cases e0 : k = 0
    · subst e0; rw [ha, v1]; norm_num [Lq41] <;> linarith [W0]""")
for k, ak, j, ub in neg:
    h.append(f"""    by_cases e{k} : k = {k}
    · subst e{k}; rw [ha, v{k+1}]; norm_num [Lq41] <;> linarith [W{k}]""")
es = ', '.join(['e0'] + [f'e{k}' for k, _, _, _ in neg])
h.append(f"""    have eL : Lq41 k = 0 := by simp [Lq41, {es}]
    rw [eL]; push_cast
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cn41 (k + 1) (by omega) {' '.join('(by omega)' for _ in negm)}
  have hs : ∑ k ∈ Finset.range {K}, ((Lq41 k : ℚ) : ℝ) = ((({frq(S)} : ℚ) : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, Lsum41]
  have hS : (((({frq(S)} : ℚ) : ℚ) : ℝ)) = {fr(S)} := by norm_num
  have := Finset.sum_le_sum hterm
  rw [hs, hS] at this
  show ({LO} : ℝ) ≤ ∑ k ∈ Finset.range {K}, a k * w k
  linarith""")
out.append('\n'.join(h))
out.append(f"""
theorem tail41 (c : ℝ) (h : {fr(c0t)} ≤ c) :
    (4 / (c ^ 3 * (((({K} : ℕ) : ℝ)) + 1))) * Real.exp (-c) ^ ({K} + 1) * (1 - Real.exp (-c))⁻¹ < {LO} := by
  have hc0 : (0 : ℝ) < {fr(c0t)} := by norm_num
  have hc : 0 < c := lt_of_lt_of_le hc0 h
  have hr : Real.exp (-c) ≤ 1 / (1 + {fr(c0t)} + {fr(c0t)} ^ 2 / 2) :=
    le_trans (Real.exp_le_exp.2 (by linarith)) (expneg_le_quad _ hc0.le)
  have hpos : (0 : ℝ) < 1 - 1 / (1 + {fr(c0t)} + {fr(c0t)} ^ 2 / 2) := by norm_num
  have h1 : 1 - 1 / (1 + {fr(c0t)} + {fr(c0t)} ^ 2 / 2) ≤ 1 - Real.exp (-c) := by linarith
  have hC : 4 / (c ^ 3 * (((({K} : ℕ) : ℝ)) + 1)) ≤ 4 / ({fr(c0t)} ^ 3 * (((({K} : ℕ) : ℝ)) + 1)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
  have hE : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hP : Real.exp (-c) ^ ({K} + 1) ≤ (1 / (1 + {fr(c0t)} + {fr(c0t)} ^ 2 / 2)) ^ ({K} + 1) :=
    pow_le_pow_left₀ hE hr _
  have hI : (1 - Real.exp (-c))⁻¹ ≤ (1 - 1 / (1 + {fr(c0t)} + {fr(c0t)} ^ 2 / 2))⁻¹ := inv_anti₀ hpos h1
  have hI0 : 0 ≤ (1 - Real.exp (-c))⁻¹ := inv_nonneg.2 (by linarith)
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul hC hP (by positivity) (by positivity)) hI hI0 (by positivity)) ?_
  rw [show ({K} + 1 : ℕ) = 7 * 43 from rfl, pow_mul]
  norm_num

theorem cb41 : {fr(c0)} ≤ (2 * Real.pi / Real.sqrt 53792) ∧ (2 * Real.pi / Real.sqrt 53792) ≤ {fr(c1)} := by
  have hs1 : {fr(s0)} ≤ Real.sqrt 53792 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 53792 ≤ {fr(s1)} := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 53792 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

/-- **E41 BRIDGE** (y² = x³ − 41²x, root number +1): a meromorphic continuation L of the Hasse-Weil L-series,
    an entire completed Λ = G · L with G analytic and nonzero at 1, the functional equation Λ(2 − s) = Λ(s),
    and Λ''(1) ≠ 0 (Λ''(1) = 2 ∫_(1,∞) log² t · F t ≥ 200, kernel-checked head + tail certificate). -/
theorem E41_bridge : ∃ L Λ G : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (EnT41.EnQ 41).toAffine L ∧
    AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
    (∀ s, Λ (2 - s) = Λ s) ∧ iteratedDeriv 2 Λ 1 ≠ 0 := by
  obtain ⟨Fr, M, κ, c, d, Gr, hMv, hcv, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr0, hmatch⟩ :=
    E41_package_c
  obtain ⟨P, Gp, F, hfg, h0, hg, hk, he, hGp, hGp0, hm, hF, hcF, hFEF, hserF⟩ :=
    plus_pair_of_scaled_kernel Fr M κ c hM hκ (fun k => (((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ))
      (EnT41.EnQ 41).toAffine.LSeries Gr hcont hFE hd hdec hser hGr hGr0 hmatch
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  obtain ⟨L, G, hL, hL1, hGa, hG1, hΛGL⟩ := split_LG (EnT41.EnQ 41) P.Λ Gp hΛ hGp (hGp0 1 (by norm_num))
    (fun s hs => hGp0 s (by linarith)) hm
  refine ⟨L, P.Λ, G, hL, hL1, hGa, hG1, hΛGL, hΛ.analyticAt 1, plus_FE P hfg h0 hg hk he, ?_⟩
  obtain ⟨hint, hd2⟩ := iteratedDeriv_two_Λ P h0 hg F hF hcF
  rw [hd2, logsq_half F hFEF hint]
  have hM0 : M = 53792 := by rw [hMv]; norm_num
  have hcc : c = 2 * Real.pi / Real.sqrt 53792 := by rw [hcv, hM0]
  obtain ⟨hc1, hc2⟩ := cb41
  rw [← hcc] at hc1 hc2
  have ha : ∀ k : ℕ, |(((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := E41_abs_le_sq (k + 1)
    have h' : |(((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hpos := logsq_pos_of_cert F (fun k => (((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ)) c hc ha
    (fun t ht => hserF t (by linarith)) {K} {LO} (head41 c hc1 hc2) (tail41 c (by linarith))
  have h2 : (0 : ℝ) < 2 * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t := by linarith
  exact_mod_cast h2.ne'

end B41

#print axioms B41.head41
#print axioms B41.tail41
#print axioms B41.E41_bridge
""")
body = '\n'.join(out)
core = open('B41Core.lean', encoding='utf-8').read()
wts = open('gen_weights.part', encoding='utf-8').read()
open('E41Bridge.lean', 'w', encoding='utf-8', newline='\n').write(core + wts + body)
print("wrote E41Bridge.lean", len(core + wts + body))
