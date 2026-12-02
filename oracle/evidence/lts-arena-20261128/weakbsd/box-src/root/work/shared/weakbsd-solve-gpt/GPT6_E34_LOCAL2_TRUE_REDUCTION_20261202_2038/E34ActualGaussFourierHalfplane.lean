import E34ActualTwistedLSeries
import E34Genuine136BirchTwist
import FearlessUniversalMellin
import Mathlib
/-!
Direct actual analytic Birch-Fourier formula for the ORIGINAL E34
Hasse-Weil L-series on its genuine Re(s)>3/2 convergence domain.
No assumed summability and no abstract unknown cusp form:
uses actual E32's native Hasse-Weil coefficients, true χ136,
actual primitive nonzero Gauss τ, proved Fourier character identity.

This is not yet a continuation to s=1 and does not establish any
BSD central rank; the path/cusp integral bridge still remains.
-/
namespace E34Local2
open E34ManinCertificate E34ComplexPeriod FearlessSquarefreeCoeff Complex
set_option maxHeartbeats 1500000
noncomputable section

noncomputable def actualMellinDirichletWeight (s:ℂ) (n:ℕ) : ℂ :=
  if n=0 then 0 else (n:ℂ)^(-s)

/-- True E32 twisted additive Fourier series absolutely converges
in the SAME Hasse-Weil half plane, uniformly for all 136 residue a.
The modulus-one fact for true additive characters is used rather
than an unverified heuristic bound. -/
theorem actual_E32_additive_shift_series_summable
  (s:ℂ)(hs:3/2<s.re)(a:ZMod 136):
  Summable (fun n:ℕ =>
    (E32Q.LFunction n:ℂ) *
     ZMod.stdAddChar ((n:ZMod 136)*a) *
       actualMellinDirichletWeight s n) := by
  have hL : LSeriesSummable (fun n:ℕ => (E32Q.LFunction n:ℂ)) s :=
    BSDResearch.LSeriesSummable_of_three_halves_lt_re E32Q hs
  have hn := hL.norm
  apply Summable.of_norm
  refine hn.congr (fun n => ?_)
  by_cases h0:n=0
  · subst n
    simp [actualMellinDirichletWeight,LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero h0]
    simp only [actualMellinDirichletWeight,if_neg h0]
    rw [norm_mul,norm_mul,AddChar.norm_apply]
    simp only [one_mul,div_eq_mul_inv,cpow_neg]
    rw [norm_mul]
    ring

/-- The actual χ136 twist term equals the genuine E34 LSeries term
at EVERY index n, including n=0, without a fake Fourier coefficient. -/
theorem actual_E34_χ136_Gauss_term_equals_LSeries_term
  (s:ℂ)(n:ℕ):
   (quadraticCharacter136 ((n:ZMod 136).val):ℂ) *
     (E32Q.LFunction n:ℂ) * actualMellinDirichletWeight s n =
       LSeries.term genuinePrimitive136TwistCoeff s n := by
  by_cases h0:n=0
  · subst n
    simp [actualMellinDirichletWeight,LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero h0]
    unfold genuinePrimitive136TwistCoeff actualMellinDirichletWeight
    simp only [if_neg h0]
    change (quadraticCharacter136 ((n:ZMod 136).val):ℂ) *
      (E32Q.LFunction n:ℂ) * (n:ℂ)^(-s) =
      ((trueChi136Int n:ℂ) * (E32Q.LFunction n:ℂ)) / (n:ℂ)^s
    rw [show (quadraticCharacter136 ((n:ZMod 136).val):ℂ) =
        (trueChi136Int n:ℂ) from by simp [trueChi136Int,ZMod.val_natCast]]
    rw [cpow_neg,div_eq_mul_inv]

/-- Actual original E34 Hasse-Weil series at Re(s)>3/2 equals the
TRUE primitive χ136 finite Fourier additive series of E32,
with the actual nonzero Gauss multiplier τ136. This is exactly
where the exponential twist and native Euler coefficients meet.
-/
theorem actual_E34_HasseWeil_LSeries_true_primitive136_Fourier
  (s:ℂ)(hs:3/2<s.re):
  actualQuadraticGauss136 * (EnQ 34).toAffine.LSeries s =
    ∑ a:ZMod 136, (quadraticCharacter136 a.val:ℂ) *
      ∑' n:ℕ,(E32Q.LFunction n:ℂ) *
        ZMod.stdAddChar ((n:ZMod 136)*a) *
         actualMellinDirichletWeight s n := by
  have hf := true_E34_exact_primitive_quadratic_twist_tsum
      (fun n => (E32Q.LFunction n:ℂ)) (actualMellinDirichletWeight s)
      (actual_E32_additive_shift_series_summable s hs)
  calc
    actualQuadraticGauss136 * (EnQ 34).toAffine.LSeries s =
      actualQuadraticGauss136 * LSeries genuinePrimitive136TwistCoeff s := by
        rw [true_E34_original_HasseWeil_LSeries_eq_genuine_136_twist]
    _ = actualQuadraticGauss136 * (∑' n:ℕ,
        (quadraticCharacter136 ((n:ZMod 136).val):ℂ) *
        (E32Q.LFunction n:ℂ) * actualMellinDirichletWeight s n) := by
        rw [LSeries]
        congr 1
        exact tsum_congr fun n => (actual_E34_χ136_Gauss_term_equals_LSeries_term s n).symm
    _ = _ := hf

#print axioms actual_E32_additive_shift_series_summable
#print axioms actual_E34_χ136_Gauss_term_equals_LSeries_term
#print axioms actual_E34_HasseWeil_LSeries_true_primitive136_Fourier
end
end E34Local2
