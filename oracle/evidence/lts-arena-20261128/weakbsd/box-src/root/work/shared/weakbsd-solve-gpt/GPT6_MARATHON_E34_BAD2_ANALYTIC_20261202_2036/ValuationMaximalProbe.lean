import Mathlib
example (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
  (IsDiscreteValuationRing.maximalIdeal R).asIdeal = IsLocalRing.maximalIdeal R := by rfl
example (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
  (IsLocalRing.maximalIdeal R).IsPrime :=
  (IsLocalRing.maximalIdeal.isMaximal R).isPrime
