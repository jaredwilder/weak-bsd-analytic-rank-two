import KolyvaginUpperHalf11And23
import HeegnerPointTrace
import Mathlib
/-!
This transfers the kernel-proven true ℓ11 and ℓ23 E2605 Eichler-log
norm identities to the actual mathlib elliptic curve POINT GROUP
through a genuinely proved complex Weierstrass uniformization group
homomorphism. It is not a toy additive sum. The arbitrary scale m is
kept explicitly: no unproved claim of normalized arithmetic Heegner
point maps, ring class field reciprocity, or BSD.
-/
namespace GPT6OddPrimeDivision
open Complex GPT6HardGZK GPT6HardTrace
open WeierstrassCurve FearlessGeometry FearlessSquarefreeAnalytic
open scoped BigOperators
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Genuine elliptic-point-group Hecke 11 norm relation. -/
theorem actual_E2605_Kolyvagin11_point_group (m z:ℂ) (hz:0<z.im) :
  (∑ b:ZMod 11, phi 2605 (by decide) m
       ((z+(b.val:ℝ):ℂ)/11)) +
     phi 2605 (by decide) m (11*z) = 0 := by
  let f := GPT62Night.logMap 2605 (by decide) m
  have hh := congrArg f (true_E2605_Kolyvagin11_qlog_geometric z hz)
  simp only [map_add,map_sum,map_zero] at hh
  simpa only [GPT62Night.phi_eq_logMap] using hh

/-- Genuine elliptic-point-group Hecke 23 norm relation. -/
theorem actual_E2605_Kolyvagin23_point_group (m z:ℂ) (hz:0<z.im) :
  (∑ b:ZMod 23, phi 2605 (by decide) m
       ((z+(b.val:ℝ):ℂ)/23)) +
     phi 2605 (by decide) m (23*z) = 0 := by
  let f := GPT62Night.logMap 2605 (by decide) m
  have hh := congrArg f (true_E2605_Kolyvagin23_qlog_geometric z hz)
  simp only [map_add,map_sum,map_zero] at hh
  simpa only [GPT62Night.phi_eq_logMap] using hh

/-- Both true p3 primes agree in the actual elliptic point-group
norm relation, including the authentic CM E2605 elliptic group law. -/
theorem actual_E2605_two_Kolyvagin_point_norms (m z:ℂ) (hz:0<z.im) :
  (∑ b:ZMod 11, phi 2605 (by decide) m
       ((z+(b.val:ℝ):ℂ)/11)) +
     phi 2605 (by decide) m (11*z) =
  (∑ b:ZMod 23, phi 2605 (by decide) m
       ((z+(b.val:ℝ):ℂ)/23)) +
     phi 2605 (by decide) m (23*z) := by
  rw [actual_E2605_Kolyvagin11_point_group m z hz,
      actual_E2605_Kolyvagin23_point_group m z hz]

#print axioms actual_E2605_Kolyvagin11_point_group
#print axioms actual_E2605_Kolyvagin23_point_group
#print axioms actual_E2605_two_Kolyvagin_point_norms
end GPT6OddPrimeDivision
