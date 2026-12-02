import ClaudeE34FareyChecks
import Mathlib
namespace E34ManinCertificate
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The actual weighted 136 cusp path sum when evaluated on an
arbitrary 48-generator assignment. -/
def actualFareyTwistSum (M:Vertex→ℤ) : ℤ :=
  ∑ a:Fin 136, quadraticCharacter136 a.val *
    (-((FareyPath a).map (fun e=>M e.idx)).sum)

/-- Independently compute the char-weighted actual Farey vector. -/
def weightedFareyVector (v:Vertex):ℤ :=
  -(∑ a:Fin 136, quadraticCharacter136 a.val *
       ((FareyPath a).countP (fun e=>e.idx=v):ℤ))

/-- Exactly matches the previously certified 40 Manin S/ST integer
row witness at all 48 level32 generators. -/
theorem true_Farey136_twist_vector :
  (List.finRange 48).all (fun v => decide (weightedFareyVector v = twistVector v)) = true := by
  decide +kernel

#print axioms true_Farey136_twist_vector
end E34ManinCertificate
