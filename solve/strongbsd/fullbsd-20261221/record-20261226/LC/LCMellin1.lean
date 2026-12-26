import Mathlib

/-! LCMellin1 (615217b5, cowboy ride volley 17): EVERY DERIVATIVE OF A MELLIN TRANSFORM.
A function g on (0, ∞) is `Tame` when it is continuous there, decays faster than every power at ∞ and is bounded by
every negative power at 0. Tame functions are stable under multiplication by log, so (Mathlib
`mellin_hasDerivAt_of_isBigO_rpow`, iterated) for every r and every s with Re s > 0:
    the r-th derivative of the Mellin transform of g at s  =  the Mellin transform of (log t)^r * g(t) at s,
and at s = 1 this is the plain integral of (log t)^r * g(t) over t > 0.
Use: g(t) = the curve's modular form at i t/√N, whose Mellin transform is the completed L-function. -/

namespace FullBSDQ.LCMellin

open Filter Topology Set MeasureTheory Asymptotics

/-- Continuous on (0, ∞), faster than every power at ∞, at most every negative power at 0. -/
def Tame (g : ℝ → ℂ) : Prop :=
  ContinuousOn g (Ioi 0) ∧ (∀ a : ℝ, g =O[atTop] fun x : ℝ => x ^ (-a)) ∧
    ∀ b : ℝ, 0 < b → g =O[𝓝[>] 0] fun x : ℝ => x ^ (-b)

/-- Near 0 from the right, a bounded function is bounded by every negative power. -/
theorem isBigO_one_rpow_neg (b : ℝ) (hb : 0 ≤ b) :
    (fun x : ℝ => x ^ (-(0 : ℝ))) =O[𝓝[>] 0] fun x : ℝ => x ^ (-b) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
  have h1 : (1 : ℝ) ≤ x ^ (-b) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2.le (by linarith)
  rw [neg_zero, Real.rpow_zero, one_mul, norm_one, Real.norm_of_nonneg (by linarith)]
  exact h1

theorem Tame.log_smul {g : ℝ → ℂ} (h : Tame g) : Tame (fun t : ℝ => Real.log t • g t) :=
  ⟨(Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)).smul h.1,
    fun a => isBigO_rpow_top_log_smul (lt_add_one a) (h.2.1 (a + 1)),
    fun b hb => isBigO_rpow_zero_log_smul (half_lt_self hb) (h.2.2 (b / 2) (half_pos hb))⟩

theorem Tame.hasDerivAt {g : ℝ → ℂ} (h : Tame g) {s : ℂ} (hs0 : 0 < s.re) :
    HasDerivAt (mellin g) (mellin (fun t : ℝ => Real.log t • g t) s) s :=
  (mellin_hasDerivAt_of_isBigO_rpow (s := s) (h.1.locallyIntegrableOn measurableSet_Ioi)
    (h.2.1 (s.re + 1)) (lt_add_one _) (h.2.2 (s.re / 2) (half_pos hs0)) (half_lt_self hs0)).2

theorem Tame.log_pow {g : ℝ → ℂ} (h : Tame g) (r : ℕ) :
    Tame (fun t : ℝ => (Real.log t : ℂ) ^ r * g t) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    have h2 := ih.log_smul
    have e : (fun t : ℝ => Real.log t • ((Real.log t : ℂ) ^ r * g t)) =
        fun t : ℝ => (Real.log t : ℂ) ^ (r + 1) * g t := by
      funext t
      rw [Complex.real_smul, pow_succ]
      ring
    rwa [e] at h2

/-- EVERY DERIVATIVE OF A MELLIN TRANSFORM of a tame function, on the half-plane Re s > 0. -/
theorem Tame.iteratedDeriv_mellin {g : ℝ → ℂ} (h : Tame g) (r : ℕ) :
    ∀ s : ℂ, 0 < s.re →
      iteratedDeriv r (mellin g) s = mellin (fun t : ℝ => (Real.log t : ℂ) ^ r * g t) s := by
  induction r with
  | zero =>
    intro s _
    simp [iteratedDeriv_zero]
  | succ r ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv r (mellin g) =ᶠ[𝓝 s] mellin (fun t : ℝ => (Real.log t : ℂ) ^ r * g t) := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
      exact ih z hz
    rw [hev.deriv_eq, ((h.log_pow r).hasDerivAt hs).deriv]
    congr 1
    funext t
    rw [Complex.real_smul, pow_succ]
    ring

/-- At s = 1 the Mellin transform is the plain integral. -/
theorem mellin_one (φ : ℝ → ℂ) : mellin φ 1 = ∫ t in Ioi (0 : ℝ), φ t := by
  unfold mellin
  first
    | exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => by simp)
    | exact MeasureTheory.setIntegral_congr measurableSet_Ioi (fun t _ => by simp)

/-- The r-th derivative at 1 is the integral of (log t)^r * g(t). -/
theorem Tame.iteratedDeriv_mellin_one {g : ℝ → ℂ} (h : Tame g) (r : ℕ) :
    iteratedDeriv r (mellin g) 1 = ∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) ^ r * g t := by
  rw [h.iteratedDeriv_mellin r 1 (by simp), mellin_one]

end FullBSDQ.LCMellin

#print axioms FullBSDQ.LCMellin.Tame.iteratedDeriv_mellin_one
#print axioms FullBSDQ.LCMellin.isBigO_one_rpow_neg
