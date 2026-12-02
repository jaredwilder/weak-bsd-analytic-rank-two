import E34NoGoodModelAtTwo
/-! Native 2-adic completion uses the integer-cast generator form of
its maximal ideal. Adapt the proven local-goodness criterion *over
abstract DVR* first, without expensive definitional reduction of Q2. -/
namespace E34Bad2
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WithZero
noncomputable section
variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem not_good_minimal_integer_two (W:WeierstrassCurve K)
    (hgen : IsLocalRing.maximalIdeal R = Ideal.span {((2:ℤ):R)})
    (h2:(2:R)≠0)
    (hc4 : (valuation K (maximalIdeal R)) W.c₄ = exp (-6:ℤ))
    (hc6 : W.c₆ = 0) :
    ¬ (W.minimal R).HasGoodReduction R := by
  have hgen' : IsLocalRing.maximalIdeal R = Ideal.span {(2:R)} := by
    simpa only [Int.cast_ofNat] using hgen
  exact not_good_minimal_from_c4_six_and_c6_zero R W hgen' h2 hc4 hc6

#print axioms not_good_minimal_integer_two
end
end E34Bad2
