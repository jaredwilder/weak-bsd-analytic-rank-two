import Mathlib
example {R:Type*} [CommRing R] (x y:R) :
 (y^2+(4*x-x^3)=0) ↔ (y^2=x^3-4*x) := by
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h
