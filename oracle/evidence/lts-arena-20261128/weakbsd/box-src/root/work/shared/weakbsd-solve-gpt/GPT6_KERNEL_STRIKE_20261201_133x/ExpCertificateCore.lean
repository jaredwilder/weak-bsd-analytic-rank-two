import Mathlib
/-!
Certified exponential evaluation core for the E2605 rational-integral
witness. A degree-33 *rational* Taylor polynomial approximates exp(x) to
absolute error < 10^-37 throughout [-1,1]. For x up to 2^k, squaring
a polynomial interval k times yields a certified exp(-x) enclosure.
The bound is MATHEMATICALLY PROVED, not delegated to Python floats.
-/
namespace GPT6Strike
open Real Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

noncomputable def expTaylor34 (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range 34, x ^ m / (m.factorial : ℝ)

/-- High precision, valid uniformly for negative *and* positive real
inputs of magnitude at most one. From Mathlib's kernel-checked Taylor
remainder theorem, the residual is below 10^-37. -/
theorem expTaylor34_abs_error (x : ℝ) (hx : |x| ≤ 1) :
    |Real.exp x - expTaylor34 x| < (1/10^37 : ℝ) := by
  have h := Real.exp_bound hx (n:=34) (by decide)
  change |Real.exp x - expTaylor34 x| ≤
    |x|^34 * ((35:ℝ) / (((34:ℕ).factorial:ℕ)*34)) at h
  have hfac : ((35:ℝ) / (((34:ℕ).factorial:ℕ)*34)) < (1/10^37:ℝ) := by
    norm_num [Nat.factorial]
  have hpow : |x|^34 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  calc
    _ ≤ |x|^34*((35:ℝ) / (((34:ℕ).factorial:ℕ)*34)) := h
    _ ≤ 1*((35:ℝ) / (((34:ℕ).factorial:ℕ)*34)) := by gcongr
    _ < (1/10^37:ℝ) := by simpa using hfac

/-- Real lower and upper rational-polynomial envelopes for exp(-x)
without any transcendental evaluation in a certificate checker. -/
theorem exp_neg_taylor34_enclosure (x : ℝ) (hx : |x| ≤ 1) :
    expTaylor34 x - (1/10^37:ℝ) < Real.exp x ∧
      Real.exp x < expTaylor34 x + (1/10^37:ℝ) := by
  have h := abs_lt.mp (expTaylor34_abs_error x hx)
  constructor <;> linarith

/-- Certified repeated-squaring of any rational bracket around exp(-x/2^k).
No loss of correctness under exponentiation, with only explicit sign premises. -/
theorem exp_neg_interval_from_squaring
    (x a b : ℝ) (k : ℕ)
    (ha : 0 ≤ a)
    (hlo : a ≤ Real.exp (-(x/((2:ℝ)^k))))
    (hhi : Real.exp (-(x/((2:ℝ)^k))) ≤ b) :
    a^(2^k) ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ b^(2^k) := by
  have hE : (Real.exp (-(x/((2:ℝ)^k))))^(2^k) = Real.exp (-x) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hne : (2:ℝ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hp : (0:ℝ) < (2:ℝ)^k := pow_pos (by norm_num) _
    push_cast
    field_simp
  constructor
  · rw [←hE]
    exact pow_le_pow_left₀ ha hlo _
  · rw [←hE]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hhi _


/-- A concrete executable certificate interface: to bound exp(-x), it
suffices to check two *finite rational polynomial* comparisons, whose
soundness is then guaranteed by the kernel-checkable Taylor theorem. -/
theorem exp_neg_from_taylor_certificate
    (x a b : ℝ) (k : ℕ)
    (hx : |-(x/((2:ℝ)^k))| ≤ 1)
    (ha : 0 ≤ a)
    (hlo : a ≤ expTaylor34 (-(x/((2:ℝ)^k))) - (1/10^37:ℝ))
    (hhi : expTaylor34 (-(x/((2:ℝ)^k))) + (1/10^37:ℝ) ≤ b) :
    a^(2^k) ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ b^(2^k) := by
  obtain ⟨hl,hu⟩ := exp_neg_taylor34_enclosure (-(x/((2:ℝ)^k))) hx
  exact exp_neg_interval_from_squaring x a b k ha
    (hlo.trans hl.le) (hu.le.trans hhi)

#print axioms expTaylor34_abs_error
#print axioms exp_neg_taylor34_enclosure
#print axioms exp_neg_interval_from_squaring
#print axioms exp_neg_from_taylor_certificate
end GPT6Strike
