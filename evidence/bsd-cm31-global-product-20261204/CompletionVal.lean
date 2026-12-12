import RatBad
namespace BSDExcept
open BSDLift IsDedekindDomain IsDiscreteValuationRing WithZero NumberField
noncomputable section
set_option maxHeartbeats 6000000
variable {K:Type*} [Field K] [NumberField K]
variable (V:HeightOneSpectrum (RingOfIntegers K))
local notation "R" => BSDLift.Rv V
local notation "L" => BSDLift.Fv V

theorem discrete_lt_one_le (x:ℤᵐ⁰) (hx:x<1) : x≤exp (-1:ℤ) := by
  by_cases h0:x=0
  · simp [h0]
  · rw [←exp_log h0,exp_le_exp]
    have hh : log x < 0 := by
      apply exp_lt_exp.mp
      simpa only [exp_log h0,exp_zero] using hx
    omega

theorem completion_generator (x:R) (hx:Valued.v (x:L)=exp (-1:ℤ)) :
    (maximalIdeal R).asIdeal=Ideal.span {x} := by
  have hx0:(x:L)≠0 := by intro h; rw [h,map_zero] at hx; exact exp_ne_zero hx.symm
  apply le_antisymm
  · intro y hy
    have hyv : Valued.v (y:L)<1 := (Valuation.mem_maximalIdeal_iff (v:=Valued.v)).mp hy
    have hdiv : Valued.v ((y:L)/(x:L))≤1 := by
      rw [Valuation.map_div,hx]
      rw [div_eq_mul_inv]
      calc
        _ ≤ exp (-1:ℤ)*(exp (-1:ℤ))⁻¹ := mul_le_mul_of_nonneg_right (discrete_lt_one_le _ hyv) zero_le
        _ = 1 := mul_inv_cancel₀ exp_ne_zero
    let z:R:=⟨(y:L)/(x:L),hdiv⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨z,?_⟩
    apply Subtype.ext
    change (y:L)=(x:L)*((y:L)/(x:L))
    field_simp
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply (Valuation.mem_maximalIdeal_iff (v:=Valued.v)).mpr
    rw [hx,←exp_zero]
    exact exp_lt_exp.mpr (by decide)

theorem completion_dvr_of_global (a:RingOfIntegers K) (ha:V.intValuation a=exp (-1:ℤ)) :
    HeightOneSpectrum.valuation L (maximalIdeal R) (algebraMap (RingOfIntegers K) L a)=exp (-1:ℤ) := by
  let x:R := algebraMap (RingOfIntegers K) R a
  have hx : Valued.v (x:L)=exp (-1:ℤ) := by
    change Valued.v (algebraMap (RingOfIntegers K) L a)=_
    exact (V.valuedAdicCompletion_eq_valuation (K:=K) a).trans ((V.valuation_of_algebraMap (K:=K) a).trans ha)
  have hx0:x≠0 := by intro h; rw [h,ZeroMemClass.coe_zero,map_zero] at hx; exact exp_ne_zero hx.symm
  change HeightOneSpectrum.valuation L (maximalIdeal R) (algebraMap R L x)=_
  rw [HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.intValuation_singleton _ hx0 (completion_generator V x hx)]

theorem completion_nat_of_global (p:ℕ) (h:V.intValuation (p:RingOfIntegers K)=exp (-1:ℤ)) :
    HeightOneSpectrum.valuation L (maximalIdeal R) (p:L)=exp (-1:ℤ) := by
  simpa only [map_natCast] using completion_dvr_of_global V (p:RingOfIntegers K) h

#print axioms completion_generator
#print axioms completion_nat_of_global
end
end BSDExcept
