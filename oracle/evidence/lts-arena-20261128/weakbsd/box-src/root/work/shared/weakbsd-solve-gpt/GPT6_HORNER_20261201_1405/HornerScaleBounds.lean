import HornerSound
/-!
A full, sound polynomial endpoint checker:
given certified rational lower/upper bounds for q=exp(-C*t), exact
integer Horner arithmetic produces lower and upper real Fourier node
bounds, with no numerical axioms or trust in Python.
-/
namespace GPT6FixedPoint

theorem polynomial_nonneg (ws : List ℕ) (q : ℝ) (hq : 0 ≤ q) :
    0 ≤ polynomial ws q := by
  induction ws with
  | nil => simp [polynomial]
  | cons w ws ih =>
    simp only [polynomial]
    exact add_nonneg (Nat.cast_nonneg w) (mul_nonneg hq ih)

theorem polynomial_mono (ws : List ℕ) (ql qu : ℝ)
    (hql : 0 ≤ ql) (hqu : ql ≤ qu) :
    polynomial ws ql ≤ polynomial ws qu := by
  induction ws with
  | nil => simp [polynomial]
  | cons w ws ih =>
    simp only [polynomial]
    have hv := polynomial_nonneg ws ql hql
    have hv' := polynomial_nonneg ws qu (le_trans hql hqu)
    have hmul : ql*polynomial ws ql ≤ qu*polynomial ws qu := by
      exact mul_le_mul hqu ih hv (le_trans hql hqu)
    simpa only [add_comm] using (add_le_add_left hmul (w:ℝ))

theorem horner_bracket_true_real
    (S ql qu : ℕ) (ws : List ℕ)
    (hS : 0 < S) (hqu : ql ≤ qu)
    (q : ℝ) (hlo : (ql:ℝ)/S ≤ q) (hhi : q ≤ (qu:ℝ)/S) :
    ((hornerLower S ql ws:ℕ):ℝ)/S ≤ polynomial ws q ∧
      polynomial ws q ≤ ((hornerUpper S qu ws:ℕ):ℝ)/S := by
  have hql : 0 ≤ (ql:ℝ)/S := by positivity
  have hq : 0 ≤ q := le_trans hql hlo
  have hqu' : 0 ≤ (qu:ℝ)/S := by positivity
  constructor
  · exact (horner_lower_sound S ql hS ws).trans
      (polynomial_mono ws ((ql:ℝ)/S) q hql hlo)
  · exact (polynomial_mono ws q ((qu:ℝ)/S) hq hhi).trans
      (horner_upper_sound S qu hS ws)

#print axioms polynomial_nonneg
#print axioms polynomial_mono
#print axioms horner_bracket_true_real
end GPT6FixedPoint
