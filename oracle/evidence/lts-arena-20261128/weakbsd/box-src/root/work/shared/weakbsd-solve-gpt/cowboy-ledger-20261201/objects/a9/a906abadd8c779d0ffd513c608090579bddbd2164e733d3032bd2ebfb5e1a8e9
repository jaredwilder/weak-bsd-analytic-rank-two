import InverseEuler
/-! Full absolute-convergence half-plane for the inverse Euler series. -/
namespace Campaign3Inverse
open NumberField IsDedekindDomain ArithmeticFunction PowerSeries
open scoped Classical

theorem pol_formula (E : WeierstrassCurve ℚ) (v : Place) :
    pol E v = 1 - C (FearlessRecurrence.localTrace (v.adicCompletionIntegers ℚ)
      (E.baseChange (v.adicCompletion ℚ)))*X +
      C (FearlessRecurrence.localQuadratic (v.adicCompletionIntegers ℚ)
      (E.baseChange (v.adicCompletion ℚ)))*X^2 := by
  unfold pol WeierstrassCurve.localPolynomial FearlessRecurrence.localTrace FearlessRecurrence.localQuadratic
  split_ifs <;> push_cast <;> simp [Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X] <;> ring

theorem coeff_quadratic (a b : ℤ) (k : ℕ) :
    (1 - C a * X + C b * X^2 : PowerSeries ℤ).coeff k =
    (if k = 0 then 1 else 0) - (if k = 1 then a else 0) +
      (if k = 2 then b else 0) := by
  have h := PowerSeries.coeff_C_mul_X_pow a 1 k
  rw [pow_one] at h
  rw [map_add,map_sub,PowerSeries.coeff_one,h,PowerSeries.coeff_C_mul_X_pow]

theorem pol_coeff_one (E : WeierstrassCurve ℚ) (v : Place) :
    (pol E v).coeff 1 = -(ser E v).coeff 1 := by
  have h := (FearlessRecurrence.actual_local_recurrence (v.adicCompletionIntegers ℚ)
    (E.baseChange (v.adicCompletion ℚ))).2.1
  change (ser E v).coeff 1 = _ at h
  rw [h,pol_formula,coeff_quadratic]
  norm_num

theorem pol_coeff_two (E : WeierstrassCurve ℚ) (v : Place) :
    (pol E v).coeff 2 = FearlessRecurrence.localQuadratic (v.adicCompletionIntegers ℚ)
      (E.baseChange (v.adicCompletion ℚ)) := by
  rw [pol_formula,coeff_quadratic]
  norm_num

theorem pol_coeff_high (E : WeierstrassCurve ℚ) (v : Place) (k : ℕ) (hk : 3 ≤ k) :
    (pol E v).coeff k = 0 := by
  rw [pol_formula,coeff_quadratic]
  simp [
    show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]

theorem pol_bound (E : WeierstrassCurve ℚ) (v : Place) (k : ℕ) :
    |((pol E v).coeff k : ℝ)| ≤ (2 * Real.sqrt v.asIdeal.absNorm)^k := by
  letI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := ℚ)).toEquiv
  rcases k with _ | _ | _ | k
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, pol_const]
    norm_num
  · rw [pol_coeff_one,Int.cast_neg,abs_neg,pow_one]
    have h := BSDResearch.local_coefficient_hasse (R := v.adicCompletionIntegers ℚ)
      (E.baseChange (v.adicCompletion ℚ)) 1
    rw [BSDResearch.local_card_eq_norm] at h
    norm_num [ser] at h ⊢
    exact h
  · rw [pol_coeff_two]
    unfold FearlessRecurrence.localQuadratic
    split_ifs
    · rw [Int.cast_natCast,abs_of_nonneg (by positivity),BSDResearch.local_card_eq_norm]
      change (v.asIdeal.absNorm:ℝ) ≤ (2 * Real.sqrt v.asIdeal.absNorm)^2
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ v.asIdeal.absNorm by positivity)]
    · simp
  · rw [pol_coeff_high E v _ (by omega)]
    simp

theorem inverse_summable (E : WeierstrassCurve ℚ) (s : ℂ) (hs : 3/2 < s.re) :
    LSeriesSummable (fun n : ℕ => (inverse E n : ℂ)) s := by
  have he : q = fun v : Place => v.asIdeal.absNorm :=
    funext fun v => (qcard v).symm.trans (BSDResearch.local_card_eq_norm v)
  unfold inverse
  rw [he]
  exact BSDResearch.eulerProduct_summable_of_hasse (pol E) (pol_const E) (pol_bound E) hs

theorem actual_inverse_summable (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ I : ArithmeticFunction ℂ, (E.LFunction : ArithmeticFunction ℂ) * I = 1 ∧
      ∀ s : ℂ, 3/2 < s.re → LSeriesSummable I s := by
  refine ⟨(inverse E : ArithmeticFunction ℂ), ?_, fun s hs => ?_⟩
  · rw [← ArithmeticFunction.intCoe_mul, global_inverse]
    exact ArithmeticFunction.intCoe_one
  · exact inverse_summable E s hs

#print axioms pol_coeff_one
#print axioms pol_coeff_two
#print axioms pol_coeff_high
#print axioms pol_bound
#print axioms inverse_summable
#print axioms actual_inverse_summable
end Campaign3Inverse
