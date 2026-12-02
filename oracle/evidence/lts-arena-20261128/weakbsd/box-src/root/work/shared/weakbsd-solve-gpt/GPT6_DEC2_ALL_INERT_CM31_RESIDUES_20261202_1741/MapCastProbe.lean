import AllTrueInertPrimeQuadraticField
#check Int.coe_castRingHom
#check Int.castRingHom
#check map_intCast
#check RingHom.map_intCast
#check Int.castRingHom_apply
#check RingHom.intCastRingHom_apply
#check QuadraticAlgebra.re_intCast
example (p:ℕ) : (Int.castRingHom (GPT6CM31AllInert.CM31modp p)) 1234 = (1234:GPT6CM31AllInert.CM31modp p) := by
  simp
example (p:ℕ) : ((1234:GPT6CM31AllInert.CM31modp p)).re = (1234:ZMod p) := by
  simp
