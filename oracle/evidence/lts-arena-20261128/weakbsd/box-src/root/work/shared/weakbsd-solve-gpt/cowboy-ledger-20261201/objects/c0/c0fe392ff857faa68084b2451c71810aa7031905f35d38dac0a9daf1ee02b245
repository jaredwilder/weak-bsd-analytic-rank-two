import CoprimeSum
/-! Multiplicative logarithmic derivatives are supported on prime powers. -/
namespace Campaign3Inverse
open Nat Finset ArithmeticFunction Complex
open scoped BigOperators

theorem log_nat_mul (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    log ((m*n : ℕ) : ℂ) = log (m:ℂ) + log (n:ℂ) := by
  rw [← Complex.natCast_log, ← Complex.natCast_log, ← Complex.natCast_log,
    Nat.cast_mul, Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn), ofReal_add]

theorem log_conv_coprime (f g : ArithmeticFunction ℂ)
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (m n : ℕ) (hc : m.Coprime n) :
    (Campaign2.logCoefficients f * g) (m*n) =
      (Campaign2.logCoefficients f * g) m * (f*g) n +
      (f*g) m * (Campaign2.logCoefficients f * g) n := by
  simp only [ArithmeticFunction.mul_apply]
  rw [coprime_antidiagonal_sum m n hc (fun i j => Campaign2.logCoefficients f i * g j)]
  simp only [Campaign2.logCoefficients, ArithmeticFunction.coe_mk, LSeries.logMul]
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨ham,ha0⟩ := Nat.mem_divisorsAntidiagonal.mp ha
  obtain ⟨hbn,hb0⟩ := Nat.mem_divisorsAntidiagonal.mp hb
  have ha1 : a.1 ≠ 0 := by
    intro hz; rw [hz,zero_mul] at ham; exact ha0 ham.symm
  have hb1 : b.1 ≠ 0 := by
    intro hz; rw [hz,zero_mul] at hbn; exact hb0 hbn.symm
  have hc' : (a.1*a.2).Coprime (b.1*b.2) := ham.symm ▸ hbn.symm ▸ hc
  rw [hf.map_mul_of_coprime hc'.coprime_mul_right.coprime_mul_right_right,
    hg.map_mul_of_coprime hc'.coprime_mul_left.coprime_mul_left_right,
    log_nat_mul _ _ ha1 hb1]
  ring

theorem mangoldt_composite_coprime (E : WeierstrassCurve ℚ)
    (m n : ℕ) (hc : m.Coprime n) (hm : m ≠ 1) (hn : n ≠ 1) :
    Mangoldt E (m*n) = 0 := by
  have hf : (A E).IsMultiplicative := (GPT62RationalEulerMult.elliptic_euler_mult E).intCast
  have hg : (I E).IsMultiplicative := (inverse_mult E).intCast
  unfold Mangoldt
  rw [log_conv_coprime _ _ hf hg _ _ hc, AI, ArithmeticFunction.one_apply_ne hm,
    ArithmeticFunction.one_apply_ne hn, mul_zero,zero_mul,add_zero]

theorem mangoldt_one (E : WeierstrassCurve ℚ) : Mangoldt E 1 = 0 := by
  unfold Mangoldt
  rw [ArithmeticFunction.mul_apply_one]
  simp [Campaign2.logCoefficients,LSeries.logMul]

#print axioms log_nat_mul
#print axioms log_conv_coprime
#print axioms mangoldt_composite_coprime
#print axioms mangoldt_one
end Campaign3Inverse
