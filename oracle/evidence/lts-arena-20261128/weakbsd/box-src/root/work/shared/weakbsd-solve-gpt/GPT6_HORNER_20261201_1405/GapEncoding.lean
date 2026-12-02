import SparseNodeCertificate
/-!
Semantic correctness of the compressed sparse exponent-gap encoding used
in the fixed-point Fourier witness. The encoding is mathematically exact:
weight w_i is at exponent minExponent + sum_{j<i} gap_j. Combined with
SparseNodeCertificate, this yields a full kernel-checkable interval for the
actual finite sparse exponential sum once the coefficient list is verified.
-/
namespace GPT6FixedPoint

def decodeGaps (minExponent : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (weight,gap) :: ws =>
      (minExponent,weight) :: decodeGaps (minExponent+gap) ws

noncomputable def evaluateTerms (terms : List (ℕ × ℕ)) (q : ℝ) : ℝ :=
  (terms.map (fun (n,w) => (w:ℝ)*q^n)).sum

theorem node_value_eq_decoded_finite_sum
    (minExponent : ℕ) (ws : List (ℕ × ℕ)) (q : ℝ) :
    sparseNodeValue minExponent ws q =
      evaluateTerms (decodeGaps minExponent ws) q := by
  induction ws generalizing minExponent with
  | nil => simp [sparseNodeValue, gapPolynomial,decodeGaps,evaluateTerms]
  | cons h ws ih =>
    rcases h with ⟨weight,gap⟩
    simp only [sparseNodeValue, gapPolynomial,decodeGaps,
      evaluateTerms,List.map_cons,List.sum_cons,Prod.mk.eta]
    have hpow : q^minExponent * q^gap = q^(minExponent+gap) :=
      (pow_add q _ _).symm
    calc
      q^minExponent * ((weight:ℝ)+q^gap*gapPolynomial ws q) =
          (weight:ℝ)*q^minExponent +
          q^(minExponent+gap)*gapPolynomial ws q := by rw [← hpow]; ring
      _ = _ := by
        change (weight:ℝ)*q^minExponent +
          q^(minExponent+gap)*gapPolynomial ws q =
          (weight:ℝ)*q^minExponent +
          evaluateTerms (decodeGaps (minExponent+gap) ws) q
        rw [← ih]
        rfl

/-- END-TO-END generic sparse fixed-point certificate, phrased in
the decoded actual coefficient/exponent list rather than Horner's
synthetic intermediate expression. -/
theorem decoded_sparse_interval
    (S qLower qUpper minExponent : ℕ) (ws : List (ℕ × ℕ))
    (hS : 0 < S) (q : ℝ)
    (hqL : (qLower:ℝ)/S ≤ q) (hqU : q ≤ (qUpper:ℝ)/S) :
    ((sparseNodeLower S qLower minExponent ws:ℕ):ℝ)/S ≤
      evaluateTerms (decodeGaps minExponent ws) q ∧
    evaluateTerms (decodeGaps minExponent ws) q ≤
      ((sparseNodeUpper S qUpper minExponent ws:ℕ):ℝ)/S := by
  simpa only [node_value_eq_decoded_finite_sum] using
    sparse_node_interval_certificate S qLower qUpper minExponent ws hS q hqL hqU

#print axioms node_value_eq_decoded_finite_sum
#print axioms decoded_sparse_interval
end GPT6FixedPoint
