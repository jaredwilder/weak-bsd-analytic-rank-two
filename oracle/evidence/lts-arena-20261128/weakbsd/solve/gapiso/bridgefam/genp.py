"""genp.py p K LO [pos]: write E{p}Bridge.lean (port of gapiso/bridge41/gen41.py to y^2 = x^3 - p^2 x) and Link{p}.lean
(port of link41/Link41.lean part (a), B41.E41_bridge_link). Exact rational checks mirror the Lean statements.
pos = 1: also give staircase lower bounds to positive coefficients (needed when the negatives alone lose)."""
import math, sys, re
from fractions import Fraction as F

HERE = __file__.rsplit('\\', 1)[0].rsplit('/', 1)[0] if ('\\' in __file__ or '/' in __file__) else '.'
B41 = HERE + '/../bridge41/'
L2u = F(6931471808, 10**10); L2l = F(6931471803, 10**10)
n = int(sys.argv[1]); K = int(sys.argv[2]); LO = int(sys.argv[3]); POS = len(sys.argv) > 4 and sys.argv[4] == '1'
P = str(n)
M = 2*(4*n)**2
rM = math.isqrt(M)
# sqrt bounds s0 <= sqrt M <= s1 (3 decimals)
s0 = F(math.isqrt(M*10**6), 1000); s1 = s0 + F(1, 1000)
assert s0**2 <= M <= s1**2
pl, ph = F(3141592, 10**6), F(3141593, 10**6)
D = 10**9
c0 = F(math.floor(2*pl/s1*D), D); c1 = F(math.ceil(2*ph/s0*D), D)
assert 2*pl >= c0*s1 and 2*ph <= c1*s0
c = 2*math.pi/math.sqrt(M); assert c0 < c < c1
c0t = F(math.floor(c0*10**5), 10**5); assert 0 < c0t <= c0

def hc_table(N):
    h = [0]*(N+1); r = math.isqrt(N)
    for a in range(-r, r+1):
        if a % 2 != 1: continue
        for b in range(-r, r+1):
            m = a*a+b*b
            if m <= N and b % 2 == 0 and (a+b) % 4 == 1:
                h[m] += a
    return h
def jac(m, nn):
    r = m % nn
    return 0 if r == 0 else (1 if pow(r, (nn-1)//2, nn) == 1 else -1)
def q(u): return 1/(1+u+u*u/2)
def Ub(k, j):
    u = (k+1)*c0; s = F(2)**j; A = j*L2u - 1 + F(1, 2**j)
    return q(u)*(A*A/u + 3*A/(s*u*u) + 4/(s*s*u**3))
def Ubf(k, j):
    u = (k+1)*float(c0); s = 2.0**j; A = j*float(L2u) - 1 + 1/s
    return (1/(1+u+u*u/2))*(A*A/u + 3*A/(s*u*u) + 4/(s*s*u**3))
def Jmax(k):
    v = (k+1)*c1; J = 0
    while v*2**(J+1) <= 8: J += 1
    return J
def Lstair(k, J):
    v = (k+1)*c1
    assert v*2**J <= 8
    return sum(L2l**2*(2*j+1)*(1 - v*F(2)**(j+1)/8)**8 for j in range(J))/v
def up(x, d=10**6): return F(math.ceil(x*d), d)
def dn(x, d=10**6): return F(math.floor(x*d), d)
def fr(x): return f"({x.numerator} / {x.denominator} : ℝ)" if x.denominator != 1 else f"({x.numerator} : ℝ)"
def frq(x): return f"({x.numerator} / {x.denominator} : ℚ)" if x.denominator != 1 else f"({x.numerator} : ℚ)"

import os
FINE = int(os.environ.get('FINE', '0'))   # k1: base-6/5 staircases (FineW) for k < k1
RR = F(6, 5); LU = F(1825, 10000); LL = F(1822, 10000); NN = 32
def FU(k):
    u = (k+1)*c0; I = 0
    while u*RR**I/2 < 60: I += 1
    s = sum(LU**2*(2*j+1)/(1+u*RR**j/NN)**NN for j in range(I))/u + 1/(1+u*RR**I/2/NN)**NN*32/u**3
    return I, s
def FLJ(k):
    v = (k+1)*c1; J = 0
    while v*RR**(J+1) <= 8: J += 1
    return J
def FL(k, J):
    v = (k+1)*c1
    return sum(LL**2*(2*j+1)*(1 - v*RR**(j+1)/8)**8 for j in range(J))/v

tab = [jac(r, n) for r in range(n)]
hh = hc_table(K+1)
a = {m: jac(m, n)*hh[m] for m in range(0, K+1)}
assert a[1] == 1
if FINE:
    J0 = FLJ(0); L0 = FL(0, J0)
else:
    J0 = Jmax(0); L0 = Lstair(0, J0)
W0 = F(math.floor(L0)); assert W0 <= L0 and W0 > 0
neg = []   # (k, a_{k+1}, j, ub, kind)   upper bound on w k
pos = []   # (k, a_{k+1}, J, lb, kind)   lower bound on w k
for k in range(1, K):
    if FINE and k < FINE:
        if a[k+1] < 0:
            I, s = FU(k); neg.append((k, a[k+1], I, up(s), 'f'))
        elif a[k+1] > 0:
            J = FLJ(k)
            if J >= 1:
                lb = dn(FL(k, J))
                if lb > 0: pos.append((k, a[k+1], J, lb, 'f'))
        continue
    if a[k+1] < 0:
        j = min(range(0, 40), key=lambda j: Ubf(k, j))
        neg.append((k, a[k+1], j, up(Ub(k, j)), 'c'))
    elif a[k+1] > 0 and POS:
        J = Jmax(k)
        if J >= 1:
            lb = dn(Lstair(k, J))
            if lb > 0: pos.append((k, a[k+1], J, lb, 'c'))
Lq = {0: W0}
for k, ak, j, ub, _ in neg: Lq[k] = ak*ub
for k, ak, J, lb, _ in pos: Lq[k] = ak*lb
S = sum(Lq.values())
qt = q(c0t)
T = (4/(c0t**3*(K+1)))*qt**(K+1)/(1-qt)
print("p", n, "K", K, "LO", LO, "c0", float(c0), "J0", J0, "L0", float(L0), "S", float(S), "T", float(T),
      "nneg", len(neg), "npos", len(pos), flush=True)
assert S >= LO > T, (float(S), float(T))
# K+1 factorization for the tail pow_mul step
f1 = max(d for d in range(1, math.isqrt(K+1)+1) if (K+1) % d == 0); f2 = (K+1)//f1

spec = sorted([k for k in Lq if k != 0])
specm = [k+1 for k in spec]
kind = {k: 'n' for k, *_ in neg}; kind.update({k: 'p' for k, *_ in pos})
out = []
out.append(f"""
/-! ### E{P} numeric certificate: Λ''(1)/2 = ∫_(1,∞) log² t · F t ≥ {LO} > 0 (head K = {K}, staircase w(0) ≥ {W0},
closed-form tail < {LO}). Coefficients a_m = (m/{P})·a_m(32a) checked by `decide +kernel`. -/
set_option maxRecDepth 400000
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 0
namespace B{P}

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

/-- the two candidate b's for a given a (b² = n − a²). -/
def cand (n : ℕ) (a : ℤ) : Finset ℤ := {{Int.sqrt ((n : ℤ) - a ^ 2), -Int.sqrt ((n : ℤ) - a ^ 2)}}

/-- O(√n) form of hcF: for each a only the two candidate b's. -/
def hcS (n m : ℕ) : ℤ :=
  (Finset.Icc (-(m : ℤ)) m).sum (fun a => ((cand n a).filter (fun b =>
      a ^ 2 + b ^ 2 = (n : ℤ) ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1)).sum (fun _ => a))

theorem filt_eq (n : ℕ) (a : ℤ) :
    (Finset.Icc (-((Nat.sqrt n : ℕ) : ℤ)) (Nat.sqrt n)).filter (fun b =>
      a ^ 2 + b ^ 2 = (n : ℤ) ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1) =
    (cand n a).filter (fun b => a ^ 2 + b ^ 2 = (n : ℤ) ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1) := by
  ext b
  simp only [cand, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨?_, h⟩
    have hb : (n : ℤ) - a ^ 2 = b * b := by linear_combination h.1.symm
    rw [hb, Int.sqrt_eq]
    rcases Int.natAbs_eq b with e | e
    · exact Or.inl e
    · exact Or.inr e
  · rintro ⟨-, h⟩
    refine ⟨?_, h⟩
    exact sq_box b (Nat.sqrt n) n (Nat.lt_succ_sqrt' n) (by nlinarith [sq_nonneg a, h.1])

theorem hcF_eq_hcS (n : ℕ) : hcF n (Nat.sqrt n) = hcS n (Nat.sqrt n) := by
  unfold hcF hcS
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← filt_eq n a, Finset.sum_filter]

theorem of_chunk (S : List ℕ) (g : ℕ → ℤ) (a B m : ℕ)
    (h : (List.range' a B).all (fun m => S.contains m || decide (0 ≤ g m)) = true)
    (h1 : a ≤ m) (h2 : m < a + B) : m ∈ S ∨ 0 ≤ g m := by
  have := List.all_eq_true.mp h m (List.mem_range'_1.mpr ⟨h1, h2⟩)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h | h
  · left; simpa using h
  · right; exact h
""")
out.append(f"def chiT{P} : List ℤ := [{', '.join(str(x) for x in tab)}]")
out.append(f"def chi{P} (m : ℕ) : ℤ := chiT{P}.getD (m % {P}) 0")
out.append(f"def cF{P} (m : ℕ) : ℤ := chi{P} m * hcS m (Nat.sqrt m)")
out.append(f"""
theorem jac{P} (m : ℕ) : jacobiSym (m : ℤ) {P} = chi{P} m := by
  rw [jacobiSym.mod_left]
  have e : ((m : ℤ) % (({P} : ℕ) : ℤ)) = ((m % {P} : ℕ) : ℤ) := by omega
  have e2 : chi{P} m = chi{P} (m % {P}) := by simp only [chi{P}, Nat.mod_mod]
  rw [e, e2]
  have hr := Nat.mod_lt m (by norm_num : {P} > 0)
  generalize m % {P} = r at hr ⊢
  interval_cases r <;> norm_num [chi{P}, chiT{P}]

theorem aval{P} (m : ℕ) (hm : m ≠ 0) : (EnT41.EnQ {P}).LFunction m = cF{P} m := by
  haveI : Fact (Nat.Prime {P}) := ⟨by norm_num⟩
  have h : (EnT41.EnQ {P}).LFunction m = jacobiSym (m : ℤ) {P} * E32Q.LFunction m := by
    rw [← EnT41.χn_eq_jacobiSym {P} m]
    exact EnT41.En_coeff_match_chi {P} (by norm_num) m hm
  rw [h, E32_LFunction_eq_hc, jac{P}, hc_fast, hcF_eq_hcS]
  rfl
""")
# each special value its own small kernel decide (the kernel cache is per declaration)
for m in [1] + specm:
    out.append(f"theorem cv{P}_{m} : cF{P} {m} = {a[m]} := by decide +kernel")
cvl = [f"cF{P} 1 = 1"] + [f"cF{P} {m} = {a[m]}" for m in specm]
out.append(f"theorem cv{P} : {' ∧ '.join(cvl)} :=\n  ⟨{', '.join(f'cv{P}_{m}' for m in [1] + specm)}⟩")
out.append(f"def spec{P} : List ℕ := [{', '.join(str(m) for m in specm)}]")
CH = int(sys.argv[5]) if len(sys.argv) > 5 else 40
nch = (K+1 + CH - 1)//CH
for i in range(nch):
    out.append(f"theorem cnC{P}_{i} : (List.range' {i*CH} {CH}).all (fun m => spec{P}.contains m || decide (0 ≤ cF{P} m)) = true := by\n  decide +kernel")
cases = '\n'.join(f"  · exact of_chunk spec{P} cF{P} {i*CH} {CH} m cnC{P}_{i} (by omega) (by omega)" for i in range(nch))
out.append(f"""theorem cn{P}0 : ∀ m < {K+1}, m ∈ spec{P} ∨ 0 ≤ cF{P} m := by
  intro m hm
  have h1 : m / {CH} * {CH} ≤ m := by omega
  have h2 : m < m / {CH} * {CH} + {CH} := by omega
  have hi : m / {CH} < {nch} := by omega
  generalize m / {CH} = i at h1 h2 hi
  interval_cases i
{cases}""")
hyps = ' → '.join(f'm ≠ {m}' for m in specm)
hs = ' '.join(f'h{i}' for i in range(len(specm)))
out.append(f"theorem cn{P} : ∀ m < {K+1}, {hyps} → 0 ≤ cF{P} m := by\n  intro m hm {hs}\n  rcases cn{P}0 m hm with h | h\n  · simp only [spec{P}, List.mem_cons, List.not_mem_nil, or_false] at h\n    omega\n  · exact h")
ite = ' else '.join([f"if k = 0 then {frq(W0)}"] + [f"if k = {k} then {frq(Lq[k])}" for k in spec]) + ' else 0'
out.append(f"def Lq{P} (k : ℕ) : ℚ := {ite}")
if not FINE:
    out.append(f"theorem Lsum{P} : ∑ k ∈ Finset.range {K}, Lq{P} k = {frq(S)} := by\n  decide +kernel")
else:
    LC = 250
    def lqv(k): return Lq.get(k, F(0))
    pref = F(0); bnd = list(range(0, K, LC)) + [K]
    for i in range(len(bnd)-1):
        a0, ln = bnd[i], bnd[i+1]-bnd[i]
        si = sum(lqv(a0+j) for j in range(ln))
        out.append(f"theorem LsC{P}_{i} : ∑ j ∈ Finset.range {ln}, Lq{P} ({a0} + j) = {frq(si)} := by\n  decide +kernel")
        newp = pref + si
        if i == 0:
            out.append(f"theorem LsP{P}_{i+1} : ∑ k ∈ Finset.range {bnd[1]}, Lq{P} k = {frq(newp)} := by\n"
                       f"  have h := LsC{P}_0\n  simpa using h")
        else:
            out.append(f"theorem LsP{P}_{i+1} : ∑ k ∈ Finset.range {bnd[i+1]}, Lq{P} k = {frq(newp)} := by\n"
                       f"  rw [show ({bnd[i+1]} : ℕ) = {a0} + {ln} from rfl, Finset.sum_range_add, LsP{P}_{i}, LsC{P}_{i}]\n  norm_num")
        pref = newp
    assert pref == S
    out.append(f"theorem Lsum{P} : ∑ k ∈ Finset.range {K}, Lq{P} k = {frq(S)} := LsP{P}_{len(bnd)-1}")
A = f"(((EnT41.EnQ {P}).LFunction (k + 1) : ℤ) : ℝ)"
h = []
h.append(f"""set_option maxHeartbeats 0 in
theorem head{P} (c : ℝ) (hc1 : {fr(c0)} ≤ c) (hc2 : c ≤ {fr(c1)}) :
    ({LO} : ℝ) ≤ ∑ k ∈ Finset.range {K}, {A} *
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => {A} with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have ha : ∀ k, a k = (cF{P} (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval{P} (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨{', '.join(['v1'] + [f'v{m}' for m in specm])}⟩ := cv{P}
  have Wb : ∀ k j : ℕ, w k ≤ (1 / (1 + ((k : ℝ) + 1) * {fr(c0)} + (((k : ℝ) + 1) * {fr(c0)}) ^ 2 / 2)) *
      ((((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j)) ^ 2 / (((k : ℝ) + 1) * {fr(c0)}) +
        3 * ((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (2 ^ j * (((k : ℝ) + 1) * {fr(c0)}) ^ 2) +
        4 / ((2 ^ j) ^ 2 * (((k : ℝ) + 1) * {fr(c0)}) ^ 3)) := by
    intro k j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_U (c * (k + 1)) (((k : ℝ) + 1) * {fr(c0)}) j (by positivity) (by nlinarith)
  have Lw : ∀ k J : ℕ, ((k : ℝ) + 1) * {fr(c1)} * 2 ^ J ≤ 8 →
      (∑ j ∈ Finset.range J, (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) *
        (1 - ((k : ℝ) + 1) * {fr(c1)} * 2 ^ (j + 1) / 8) ^ 8) / (((k : ℝ) + 1) * {fr(c1)}) ≤ w k := by
    intro k J hJ
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_L (c * (k + 1)) (((k : ℝ) + 1) * {fr(c1)}) J (by positivity) (by nlinarith) hJ
""")
if FINE:
    h.append(f"""  have FUw : ∀ k I : ℕ, w k ≤ (∑ j ∈ Finset.range I, (1825 / 10000 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) *
      (1 / (1 + ((k : ℝ) + 1) * {fr(c0)} * (6 / 5 : ℝ) ^ j / ((32 : ℕ) : ℝ)) ^ (32 : ℕ))) / (((k : ℝ) + 1) * {fr(c0)}) +
        (1 / (1 + ((k : ℝ) + 1) * {fr(c0)} * (6 / 5 : ℝ) ^ I / 2 / ((32 : ℕ) : ℝ)) ^ (32 : ℕ)) *
          (32 / (((k : ℝ) + 1) * {fr(c0)}) ^ 3) := by
    intro k I
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact FW.w2_FUn (c * (k + 1)) (((k : ℝ) + 1) * {fr(c0)}) (1825 / 10000) (6 / 5) I 32 (by positivity)
      (by nlinarith) (by norm_num) FW.log65_hi (by norm_num)
  have FLw : ∀ k J : ℕ, ((k : ℝ) + 1) * {fr(c1)} * (6 / 5 : ℝ) ^ J ≤ 8 →
      (∑ j ∈ Finset.range J, (1822 / 10000 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) *
        (1 - ((k : ℝ) + 1) * {fr(c1)} * (6 / 5 : ℝ) ^ (j + 1) / 8) ^ 8) / (((k : ℝ) + 1) * {fr(c1)}) ≤ w k := by
    intro k J hJ
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact FW.w2_FL (c * (k + 1)) (((k : ℝ) + 1) * {fr(c1)}) (1822 / 10000) (6 / 5) J (by positivity)
      (by nlinarith) (by norm_num) (by norm_num) FW.log65_lo hJ
  have W0 : ({W0.numerator} : ℝ) ≤ w 0 :=
    le_trans (by norm_num [Finset.sum_range_succ]) (FLw 0 {J0} (by norm_num))""")
else:
    h.append(f"""  have W0 : ({W0.numerator} : ℝ) ≤ w 0 :=
    le_trans (by norm_num [Finset.sum_range_succ]) (Lw 0 {J0} (by norm_num))""")
for k, ak, j, ub, kd in neg:
    if kd == 'f':
        h.append(f"  have W{k} : w {k} ≤ {fr(ub)} := le_trans (FUw {k} {j}) (by norm_num [Finset.sum_range_succ])")
    else:
        h.append(f"  have W{k} : w {k} ≤ {fr(ub)} := le_trans (Wb {k} {j}) (by norm_num)")
for k, ak, J, lb, kd in pos:
    lw = 'FLw' if kd == 'f' else 'Lw'
    h.append(f"  have W{k} : {fr(lb)} ≤ w {k} := le_trans (by norm_num [Finset.sum_range_succ]) ({lw} {k} {J} (by norm_num))")
h.append(f"""  have hterm : ∀ k ∈ Finset.range {K}, ((Lq{P} k : ℚ) : ℝ) ≤ a k * w k := by
    intro k hk
    have hkK : k < {K} := Finset.mem_range.mp hk
    by_cases e0 : k = 0
    · subst e0; rw [ha, v1]; norm_num [Lq{P}] <;> linarith [W0]""")
for k in spec:
    h.append(f"""    by_cases e{k} : k = {k}
    · subst e{k}; rw [ha, v{k+1}]; norm_num [Lq{P}] <;> linarith [W{k}]""")
es = ', '.join(['e0'] + [f'e{k}' for k in spec])
h.append(f"""    have eL : Lq{P} k = 0 := by simp [Lq{P}, {es}]
    rw [eL]; push_cast
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cn{P} (k + 1) (by omega) {' '.join('(by omega)' for _ in specm)}
  have hs : ∑ k ∈ Finset.range {K}, ((Lq{P} k : ℚ) : ℝ) = ((({frq(S)} : ℚ) : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, Lsum{P}]
  have hS : (((({frq(S)} : ℚ) : ℚ) : ℝ)) = {fr(S)} := by norm_num
  have := Finset.sum_le_sum hterm
  rw [hs, hS] at this
  show ({LO} : ℝ) ≤ ∑ k ∈ Finset.range {K}, a k * w k
  linarith""")
out.append('\n'.join(h))
out.append(f"""
theorem tail{P} (c : ℝ) (h : {fr(c0t)} ≤ c) :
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
  rw [show ({K} + 1 : ℕ) = {f1} * {f2} from rfl, pow_mul]
  norm_num

theorem cb{P} : {fr(c0)} ≤ (2 * Real.pi / Real.sqrt {M}) ∧ (2 * Real.pi / Real.sqrt {M}) ≤ {fr(c1)} := by
  have hs1 : {fr(s0)} ≤ Real.sqrt {M} := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt {M} ≤ {fr(s1)} := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt {M} := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

/-- **E{P} BRIDGE** (y² = x³ − {P}²x, root number +1): a meromorphic continuation L of the Hasse-Weil L-series,
    an entire completed Λ = G · L with G analytic and nonzero at 1, the functional equation Λ(2 − s) = Λ(s),
    and Λ''(1) ≠ 0 (Λ''(1) = 2 ∫_(1,∞) log² t · F t ≥ {2*LO}, kernel-checked head + tail certificate). -/
theorem E{P}_bridge : ∃ L Λ G : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (EnT41.EnQ {P}).toAffine L ∧
    AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
    (∀ s, Λ (2 - s) = Λ s) ∧ iteratedDeriv 2 Λ 1 ≠ 0 := by
  obtain ⟨Fr, M, κ, c, d, Gr, hMv, hcv, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr0, hmatch⟩ :=
    E{P}_package_c
  obtain ⟨P, Gp, F, hfg, h0, hg, hk, he, hGp, hGp0, hm, hF, hcF, hFEF, hserF⟩ :=
    plus_pair_of_scaled_kernel Fr M κ c hM hκ (fun k => (((EnT41.EnQ {P}).LFunction (k + 1) : ℤ) : ℝ))
      (EnT41.EnQ {P}).toAffine.LSeries Gr hcont hFE hd hdec hser hGr hGr0 hmatch
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  obtain ⟨L, G, hL, hL1, hGa, hG1, hΛGL⟩ := split_LG (EnT41.EnQ {P}) P.Λ Gp hΛ hGp (hGp0 1 (by norm_num))
    (fun s hs => hGp0 s (by linarith)) hm
  refine ⟨L, P.Λ, G, hL, hL1, hGa, hG1, hΛGL, hΛ.analyticAt 1, plus_FE P hfg h0 hg hk he, ?_⟩
  obtain ⟨hint, hd2⟩ := iteratedDeriv_two_Λ P h0 hg F hF hcF
  rw [hd2, logsq_half F hFEF hint]
  have hM0 : M = {M} := by rw [hMv]; norm_num
  have hcc : c = 2 * Real.pi / Real.sqrt {M} := by rw [hcv, hM0]
  obtain ⟨hc1, hc2⟩ := cb{P}
  rw [← hcc] at hc1 hc2
  have ha : ∀ k : ℕ, |(((EnT41.EnQ {P}).LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := E{P}_abs_le_sq (k + 1)
    have h' : |(((EnT41.EnQ {P}).LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hpos := logsq_pos_of_cert F (fun k => (((EnT41.EnQ {P}).LFunction (k + 1) : ℤ) : ℝ)) c hc ha
    (fun t ht => hserF t (by linarith)) {K} {LO} (head{P} c hc1 hc2) (tail{P} c (by linarith))
  have h2 : (0 : ℝ) < 2 * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t := by linarith
  exact_mod_cast h2.ne'

end B{P}

#print axioms B{P}.head{P}
#print axioms B{P}.tail{P}
#print axioms B{P}.E{P}_bridge
""")
body = '\n'.join(out)

core = open(B41 + 'B41Core.lean', encoding='utf-8').read()
i0 = core.index('/-- The E41 package, constants exposed')
i1 = core.index('/-! ### The sign-plus self-dual pair. -/')
pkg = f"""/-- |a_m(E_{P})| ≤ m² (twist of 32a by the Jacobi symbol mod {P}); copy of E41_abs_le_sq. -/
theorem E{P}_abs_le_sq (m : ℕ) : |(EnT41.EnQ {P}).LFunction m| ≤ (m : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  haveI : Fact (Nat.Prime {P}) := ⟨by norm_num⟩
  have h := EnT41.En_coeff_match_chi {P} (by norm_num) m hm.ne'
  rw [EnT41.χn_eq_jacobiSym {P} m] at h
  change |(EnT41.EnQ {P}).LFunction m| ≤ (m : ℤ) ^ 2
  rw [h, abs_mul]
  have hχ : |jacobiSym (m : ℤ) {P}| ≤ 1 := by
    rcases jacobiSym.trichotomy (m : ℤ) {P} with h | h | h <;> simp [h]
  have := E32_abs_le_sq m
  calc |jacobiSym (m : ℤ) {P}| * |E32Q.LFunction m| ≤ 1 * |E32Q.LFunction m| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (m : ℤ) ^ 2 := by linarith

"""
blk = core[i0:i1]
blk = blk.replace('E41_package_c', f'E{P}_package_c').replace('E41_abs_le_sq', f'E{P}_abs_le_sq')
blk = blk.replace('The E41 package', f'The E{P} package').replace('M = 2·164²', f'M = 2·{4*n}²')
blk = re.sub(r'(?<![A-Za-z0-9_])41(?![0-9])', P, blk)
core2 = core[:i0] + pkg + blk + core[i1:]
core2 = core2.replace('namespace B41', f'namespace B{P}').replace('end B41', f'end B{P}').replace('B41.', f'B{P}.')
core2 = core2.replace('E41_package_c', f'E{P}_package_c')
wts = open(B41 + 'gen_weights.part', encoding='utf-8').read()
wts = wts.replace('namespace B41', f'namespace B{P}').replace('end B41', f'end B{P}').replace('B41.', f'B{P}.')
assert 'B41' not in core2 + wts
fine = ''
if FINE:
    fw = open(HERE + '/FineW.lean', encoding='utf-8').read()
    fw = fw[fw.index('/-! bridgefam / FineW'):fw.index('#print axioms FW.w2_FUn')]
    fine = '\n' + fw.replace('B137.', f'B{P}.') + '\n'
full = core2 + wts + fine + body
open(HERE + f'/E{P}Bridge.lean', 'w', encoding='utf-8', newline='\n').write(full)
print(f"wrote E{P}Bridge.lean", len(full))

# ---- link (a): port of B41.E41_bridge_link ----
lk = open(B41 + '../link41/Link41.lean', encoding='utf-8').read()
j0 = lk.index('/-- a_n(E41) as complex numbers. -/')
j1 = lk.index('/-- **(c), E41 side (CLEAN)**')
seg = lk[j0:j1]
seg = seg.replace('/-- a_n(E32) as complex numbers. -/\nnoncomputable def linkE32 (n : ℕ) : ℂ := ((E32Q.LFunction n : ℤ) : ℂ)\n', '')
seg = seg.replace('M = 53792', f'M = {M}').replace('Real.sqrt 53792', f'Real.sqrt {M}')
seg = seg.replace(') 300 100 (head41', f') {K} {LO} (head41')
for s_ in ['linkA41', 'linkG41', 'E41_bridge_link', 'E41_package_c', 'E41_abs_le_sq', 'head41', 'tail41', 'cb41']:
    seg = seg.replace(s_, s_.replace('41', P))
seg = seg.replace('g41', f'g{P}').replace('E41', f'E{P}')
seg = re.sub(r'(?<![A-Za-z0-9_])41(?![0-9])', P, seg)
assert 'L41.qser' in seg and 'L41.mellin_one_symbol' in seg
link = f"""import E{P}Bridge
import Link41B
/-! bridgefam / Link{P} (Claude Opus 5.5, 2026-12-02): port of link41/Link41.lean part (a) to y² = x³ − {P}²x.
 `B{P}.E{P}_bridge_link` : E{P}_bridge + the Mellin identity at s = 1 + Fr = g{P}(i·b·x) + Λ(1) = b⁻¹·φ_g{P}(0).
 Uses only the generic L41.qser / L41.qe / L41.mellin_one_symbol / GapP.φ from Link41B (CLEAN). -/
set_option maxHeartbeats 4000000
open Filter Asymptotics MeasureTheory Set Complex
open scoped Topology

namespace B{P}

{seg}end B{P}

#print axioms B{P}.E{P}_bridge_link
"""
open(HERE + f'/Link{P}.lean', 'w', encoding='utf-8', newline='\n').write(link)
print(f"wrote Link{P}.lean", len(link))
