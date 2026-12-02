import SparseHorner
/-!
Complete algebraic certificate for sparse Fourier endpoint evaluation:
S=10^35, q=exp(-C*t), nonnegative integer CM coefficients grouped into
positive/negative sparse lists. Once a rational exponential enclosure is
supplied, EVERY integer Horner bound is already proved by Lean, including
the final q^minExponent factor. No trust in Python's floor/ceil arithmetic.
-/
namespace GPT6FixedPoint

def sparseNodeLower (S q minExponent : ℕ) (ws : List (ℕ × ℕ)) : ℕ :=
  mulFloor S (powLower S q minExponent) (sparseHornerLower S q ws)

def sparseNodeUpper (S q minExponent : ℕ) (ws : List (ℕ × ℕ)) : ℕ :=
  mulUpper S (powUpper S q minExponent) (sparseHornerUpper S q ws)

noncomputable def sparseNodeValue (minExponent : ℕ)
    (ws : List (ℕ × ℕ)) (q : ℝ) : ℝ :=
  q^minExponent * gapPolynomial ws q

theorem sparse_node_floor_sound (S q minExponent : ℕ)
    (ws : List (ℕ × ℕ)) (hS : 0 < S) :
    ((sparseNodeLower S q minExponent ws:ℕ):ℝ)/S ≤
      sparseNodeValue minExponent ws ((q:ℝ)/S) := by
  have hp := power_floor_sound S q minExponent hS
  have hh := sparse_horner_lower_sound S q hS ws
  have hr := floor_real S (powLower S q minExponent)
      (sparseHornerLower S q ws) hS
  have hnon : 0 ≤ (((sparseHornerLower S q ws:ℕ):ℝ)/S) := by positivity
  have hi := mul_le_mul hp hh hnon (pow_nonneg (by positivity : 0 ≤ (q:ℝ)/S) _)
  unfold sparseNodeLower sparseNodeValue
  exact hr.trans hi

theorem sparse_node_upper_sound (S q minExponent : ℕ)
    (ws : List (ℕ × ℕ)) (hS : 0 < S) :
    sparseNodeValue minExponent ws ((q:ℝ)/S) ≤
      ((sparseNodeUpper S q minExponent ws:ℕ):ℝ)/S := by
  have hp := power_upper_sound S q minExponent hS
  have hh := sparse_horner_upper_sound S q hS ws
  have hr := upper_real S (powUpper S q minExponent)
      (sparseHornerUpper S q ws) hS
  have hnon := gapPolynomial_nonneg ws ((q:ℝ)/S)
    (by positivity : 0 ≤ (q:ℝ)/S)
  have hi := mul_le_mul hp hh hnon
    (by positivity : 0 ≤ (((powUpper S q minExponent:ℕ):ℝ)/S))
  unfold sparseNodeUpper sparseNodeValue
  exact hi.trans hr

theorem sparse_node_mono (ws : List (ℕ × ℕ)) (minExponent : ℕ)
    (ql qh : ℝ) (hl : 0 ≤ ql) (hh : ql ≤ qh) :
    sparseNodeValue minExponent ws ql ≤
      sparseNodeValue minExponent ws qh := by
  unfold sparseNodeValue
  have hp : ql^minExponent ≤ qh^minExponent :=
    pow_le_pow_left₀ hl hh minExponent
  have hv := gapPolynomial_mono ws ql qh hl hh
  have hn := gapPolynomial_nonneg ws ql hl
  exact mul_le_mul hp hv hn (pow_nonneg (le_trans hl hh) _)

/-- The production certificate: TWO integer computations enclose a
TRUE real sparse exponential sum at q, provided independently verified
rational exp bounds qLower/S ≤ q ≤ qUpper/S. -/
theorem sparse_node_interval_certificate
    (S qLower qUpper minExponent : ℕ) (ws : List (ℕ × ℕ))
    (hS : 0 < S) (q : ℝ)
    (hqL : (qLower:ℝ)/S ≤ q) (hqU : q ≤ (qUpper:ℝ)/S) :
    ((sparseNodeLower S qLower minExponent ws:ℕ):ℝ)/S ≤
      sparseNodeValue minExponent ws q ∧
    sparseNodeValue minExponent ws q ≤
      ((sparseNodeUpper S qUpper minExponent ws:ℕ):ℝ)/S := by
  have hL : 0 ≤ ((qLower:ℝ)/S) := by positivity
  have hq : 0 ≤ q := le_trans hL hqL
  constructor
  · exact (sparse_node_floor_sound S qLower minExponent ws hS).trans
      (sparse_node_mono ws minExponent _ _ hL hqL)
  · exact (sparse_node_mono ws minExponent _ _ hq hqU).trans
      (sparse_node_upper_sound S qUpper minExponent ws hS)

#print axioms sparse_node_floor_sound
#print axioms sparse_node_upper_sound
#print axioms sparse_node_mono
#print axioms sparse_node_interval_certificate
end GPT6FixedPoint
