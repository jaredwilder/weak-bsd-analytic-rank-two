import Mathlib
#check ENat.map_natCast
#check ENat.map_coe
#check WithTop.map_coe
#check WithTop.coe_eq_coe
#check WithTop.coe_inj
#check WithTop.coe_injective
#check WithTop.coe_eq_zero
#check WithTop.map_natCast
#check WithTop.coe_eq_zero
#check ENat.map
example (k:ℕ): (0:WithTop ℤ) ≠ ENat.map Nat.cast (↑(k+1:ℕ):ENat) := by
  simp [ENat.map]
