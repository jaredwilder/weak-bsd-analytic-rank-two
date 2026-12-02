import PowerCertificate
/-!
A fully kernel-checkable SPARSE Horner core. The 100k-term E2605 Fourier
certificate has only 9033 nonzero coefficients; its positive/negative
polynomials are represented as ascending exponent gaps. Every multiplication
and every integer floor or ceiling is accounted for here. No large input
data is assumed, and no numerical inequality is stated without its proof.
-/
namespace GPT6FixedPoint

def gapPolynomial : List (ℕ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | (weight,gap) :: ws, q => (weight:ℝ) + q^gap * gapPolynomial ws q

def sparseHornerLower (S q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (weight,gap) :: ws =>
      weight*S + mulFloor S (powLower S q gap) (sparseHornerLower S q ws)

def sparseHornerUpper (S q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (weight,gap) :: ws =>
      weight*S + mulUpper S (powUpper S q gap) (sparseHornerUpper S q ws)

theorem gapPolynomial_nonneg (ws : List (ℕ × ℕ)) (q : ℝ) (hq : 0 ≤ q) :
    0 ≤ gapPolynomial ws q := by
  induction ws with
  | nil => simp [gapPolynomial]
  | cons h ws ih =>
    rcases h with ⟨weight,gap⟩
    simp only [gapPolynomial]
    exact add_nonneg (Nat.cast_nonneg weight)
      (mul_nonneg (pow_nonneg hq gap) ih)

theorem gapPolynomial_mono (ws : List (ℕ × ℕ)) (ql qu : ℝ)
    (hl : 0 ≤ ql) (hle : ql ≤ qu) :
    gapPolynomial ws ql ≤ gapPolynomial ws qu := by
  induction ws with
  | nil => simp [gapPolynomial]
  | cons h ws ih =>
    rcases h with ⟨weight,gap⟩
    simp only [gapPolynomial]
    have hp : ql^gap ≤ qu^gap := pow_le_pow_left₀ hl hle _
    have hnon := gapPolynomial_nonneg ws ql hl
    have hpower : ql^gap * gapPolynomial ws ql ≤
        qu^gap * gapPolynomial ws qu := by
      exact mul_le_mul hp ih hnon (pow_nonneg (le_trans hl hle) _)
    simpa only [add_comm] using add_le_add_left hpower (weight:ℝ)

theorem sparse_horner_lower_sound
    (S q : ℕ) (hS : 0 < S) (ws : List (ℕ × ℕ)) :
    ((sparseHornerLower S q ws:ℕ):ℝ)/S ≤
      gapPolynomial ws ((q:ℝ)/S) := by
  induction ws with
  | nil => simp [sparseHornerLower,gapPolynomial]
  | cons h ws ih =>
    rcases h with ⟨weight,gap⟩
    have hq : (0:ℝ) ≤ (q:ℝ)/S := by positivity
    have hpower := power_floor_sound S q gap hS
    have hmul := floor_real S (powLower S q gap)
      (sparseHornerLower S q ws) hS
    have hlo : (((sparseHornerLower S q (⟨weight,gap⟩ :: ws):ℕ):ℝ)/S) =
        (weight:ℝ) + ((mulFloor S (powLower S q gap)
          (sparseHornerLower S q ws):ℕ):ℝ)/S := by
      simp only [sparseHornerLower,Nat.cast_add,Nat.cast_mul]
      have hs : (S:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS)
      field_simp
    rw [hlo]
    calc
      _ ≤ (weight:ℝ) +
          (((powLower S q gap:ℕ):ℝ)/S) *
          (((sparseHornerLower S q ws:ℕ):ℝ)/S) := by
          simpa only [add_comm] using add_le_add_left hmul (weight:ℝ)
      _ ≤ (weight:ℝ) +
          ((q:ℝ)/S)^gap * gapPolynomial ws ((q:ℝ)/S) := by
          have hr : 0 ≤ (((sparseHornerLower S q ws:ℕ):ℝ)/S) := by positivity
          have hi := mul_le_mul hpower ih hr (pow_nonneg hq _)
          simpa only [add_comm] using add_le_add_left hi (weight:ℝ)
      _ = gapPolynomial (⟨weight,gap⟩ :: ws) ((q:ℝ)/S) := rfl

theorem sparse_horner_upper_sound
    (S q : ℕ) (hS : 0 < S) (ws : List (ℕ × ℕ)) :
    gapPolynomial ws ((q:ℝ)/S) ≤
      ((sparseHornerUpper S q ws:ℕ):ℝ)/S := by
  induction ws with
  | nil => simp [sparseHornerUpper,gapPolynomial]
  | cons h ws ih =>
    rcases h with ⟨weight,gap⟩
    have hq : (0:ℝ) ≤ (q:ℝ)/S := by positivity
    have hpower := power_upper_sound S q gap hS
    have hmul := upper_real S (powUpper S q gap)
      (sparseHornerUpper S q ws) hS
    have hhi : (((sparseHornerUpper S q (⟨weight,gap⟩ :: ws):ℕ):ℝ)/S) =
        (weight:ℝ) + ((mulUpper S (powUpper S q gap)
          (sparseHornerUpper S q ws):ℕ):ℝ)/S := by
      simp only [sparseHornerUpper,Nat.cast_add,Nat.cast_mul]
      have hs : (S:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS)
      field_simp
    rw [hhi]
    calc
      gapPolynomial (⟨weight,gap⟩ :: ws) ((q:ℝ)/S) =
          (weight:ℝ) + ((q:ℝ)/S)^gap * gapPolynomial ws ((q:ℝ)/S) := rfl
      _ ≤ (weight:ℝ) +
          (((powUpper S q gap:ℕ):ℝ)/S) *
          (((sparseHornerUpper S q ws:ℕ):ℝ)/S) := by
          have hr := gapPolynomial_nonneg ws ((q:ℝ)/S) hq
          have hi := mul_le_mul hpower ih hr
            (by positivity : 0 ≤ (((powUpper S q gap:ℕ):ℝ)/S))
          simpa only [add_comm] using add_le_add_left hi (weight:ℝ)
      _ ≤ (weight:ℝ) + ((mulUpper S (powUpper S q gap)
          (sparseHornerUpper S q ws):ℕ):ℝ)/S := by
          simpa only [add_comm] using add_le_add_left hmul (weight:ℝ)

#print axioms gapPolynomial_nonneg
#print axioms gapPolynomial_mono
#print axioms sparse_horner_lower_sound
#print axioms sparse_horner_upper_sound
end GPT6FixedPoint
