import SignPolynomial
/-! For actual elliptic heat, a finite sign-crossing certificate needs
only a weak sign condition: strict positive mass follows from its true tail. -/
namespace FearlessSignVariation
open FearlessUniversalCloseV3 FearlessUniversalFricke FearlessUniversalMomentBound
open FearlessWallRoutes Complex MeasureTheory Set Filter Polynomial
open scoped BigOperators
set_option maxHeartbeats 10000000

def CrossingCertificate (E:WeierstrassCurve ℚ) (c:ℝ) (roots:Finset ℝ) : Prop :=
  ∀ t>1, 0 ≤ F E c t * ∏ a ∈ roots, ((Real.log t)^2-a)

theorem tail_separator_positive (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (roots:Finset ℝ) (p:ℕ) :
    ∃ a b:ℝ, 1≤a ∧ a<b ∧ ∀ t∈Ioo a b,
      0 < F E c t * (Real.log t)^p * (separator roots).eval ((Real.log t)^2) := by
  let S : ℝ := ∑ x ∈ roots, |x|
  have hS : 0≤S := Finset.sum_nonneg fun _ _=>abs_nonneg _
  let a := max (max 1 (64/c)) (Real.exp (1+S))
  have ha : 1≤a := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨a,a+1,ha,by linarith,?_⟩
  intro t ht
  have ht1 : 1<t := ha.trans_lt ht.1
  have hct : 64≤c*t := by
    have hh : 64/c ≤ t := ((le_max_right (1:ℝ) (64/c)).trans
      (le_max_left _ _)).trans ht.1.le
    have hh' := (div_le_iff₀ hc).mp hh
    simpa [mul_comm] using hh'
  have hf : 0<F E c t := (half_pos (Real.exp_pos _)).trans_le
    (FearlessExplicitUniversalBound.F_lower E c t hc (by linarith) hct)
  have hlog : 1+S < Real.log t := by
    have hh := Real.log_lt_log (Real.exp_pos (1+S))
      ((le_max_right (max 1 (64/c)) (Real.exp (1+S))).trans_lt ht.1)
    simpa only [Real.log_exp] using hh
  have hP : 0 < (separator roots).eval ((Real.log t)^2) := by
    rw [separator_eval]
    apply Finset.prod_pos
    intro x hx
    have hxs : x≤S := (le_abs_self x).trans
      (Finset.single_le_sum (fun y _=>abs_nonneg y) hx)
    have hl : 1<Real.log t := by linarith
    have hh : Real.log t ≤ (Real.log t)^2 := by nlinarith
    linarith
  exact mul_pos (mul_pos hf (pow_pos (Real.log_pos ht1) _)) hP

theorem crossing_cap (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (h:FrickeLaw E c ε) (p:ℕ) (hp:ε=(-1:ℂ)^p)
    (roots:Finset ℝ) (hcross:CrossingCertificate E c roots) :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation E.toAffine L ∧
      meromorphicOrderAt L 1=r ∧ r≤p+2*roots.card := by
  apply sign_polynomial_cap E c hc ε h p roots.card hp (separator roots) (separator_degree roots)
  · intro t ht
    rw [separator_eval]
    have hh := mul_nonneg (hcross t ht) (pow_nonneg (Real.log_nonneg ht.le) p)
    simpa only [mul_right_comm] using hh
  · exact tail_separator_positive E c hc roots p

theorem no_crossings_cap (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (h:FrickeLaw E c ε) (p:ℕ) (hp:ε=(-1:ℂ)^p)
    (hn:∀ t>1, 0≤F E c t) :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation E.toAffine L ∧
      meromorphicOrderAt L 1=r ∧ r≤p := by
  have hcert : CrossingCertificate E c ∅ := by
    intro t ht
    simpa using hn t ht
  simpa using crossing_cap E c hc ε h p hp ∅ hcert

theorem one_crossing_cap (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (h:FrickeLaw E c ε) (p:ℕ) (hp:ε=(-1:ℂ)^p)
    (a:ℝ) (ha:1<a)
    (hneg:∀ t∈Ioo 1 a, F E c t≤0)
    (hpos:∀ t>a, 0≤F E c t) :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation E.toAffine L ∧
      meromorphicOrderAt L 1=r ∧ r≤p+2 := by
  have hcert : CrossingCertificate E c {Real.log a ^ 2} := by
    intro t ht
    simp only [Finset.prod_singleton]
    rcases lt_trichotomy t a with hlt|heq|hgt
    · have hlog := Real.log_lt_log (show 0<t by linarith) hlt
      have hh := pow_le_pow_left₀ (Real.log_nonneg ht.le) hlog.le 2
      exact mul_nonneg_of_nonpos_of_nonpos (hneg t ⟨ht,hlt⟩) (sub_nonpos.mpr hh)
    · subst t
      simp
    · have hlog := Real.log_lt_log (show 0<a by linarith) hgt
      have hh := pow_le_pow_left₀ (Real.log_nonneg ha.le) hlog.le 2
      exact mul_nonneg (hpos t hgt) (sub_nonneg.mpr hh)
  simpa using crossing_cap E c hc ε h p hp {Real.log a^2} hcert

#print axioms tail_separator_positive
#print axioms crossing_cap
#print axioms no_crossings_cap
#print axioms one_crossing_cap
end FearlessSignVariation
