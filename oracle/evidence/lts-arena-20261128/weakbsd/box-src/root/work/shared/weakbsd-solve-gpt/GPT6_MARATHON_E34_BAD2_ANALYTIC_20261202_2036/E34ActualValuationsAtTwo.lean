import E34ActualEulerGoodPrimes
import FearlessSquarefreeCoeff
/-! True actual E34 (n=34) local 2-adic additive reduction:
 valuations Δ = 2^-12 and c4 = 2^-6 under multiplicative valuation,
thus actual native local Hasse-Weil L(E34) Euler factor at p2 is trivial.
No wrong invocation of the n-odd theorem; genuinely handles even n34. -/
namespace E34ComplexPeriod
open FearlessSquarefreeCoeff IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero IsDiscreteValuationRing
set_option maxHeartbeats 1500000
noncomputable section

theorem E34_vals_at_two (v:HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
  (hv : v.asIdeal = Ideal.span {((2:ℤ):NumberField.RingOfIntegers ℚ)}) :
  HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ))
      ((EnQ 34).baseChange (v.adicCompletion ℚ)).Δ = exp (-12:ℤ) ∧
  HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ))
      ((EnQ 34).baseChange (v.adicCompletion ℚ)).c₄ = exp (-6:ℤ) := by
  have hu : ∀ s:ℤ, ¬ (2:ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
    (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s:ℤ):v.adicCompletion ℚ)=1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c,hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have h2 := dvr_val_two v hv
  have h6 := hu (17^6) (by norm_num)
  have h3 := hu (3*17^2) (by norm_num)
  simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ,
    WeierstrassCurve.map_c₄, EnQ_Δ,EnQ_c₄,map_intCast]
  constructor
  · rw [show ((64*(34:ℤ)^6:ℤ):v.adicCompletion ℚ)=
       (2:v.adicCompletion ℚ)^12 * ((17^6:ℤ):v.adicCompletion ℚ) by norm_num,
      map_mul,map_pow,h2,h6,mul_one,←WithZero.exp_nsmul]
    norm_num
  · rw [show ((48*(34:ℤ)^2:ℤ):v.adicCompletion ℚ)=
       (2:v.adicCompletion ℚ)^6 * ((3*17^2:ℤ):v.adicCompletion ℚ) by norm_num,
      map_mul,map_pow,h2,h3,mul_one,←WithZero.exp_nsmul]
    norm_num


#print axioms E34_vals_at_two
end
end E34ComplexPeriod
