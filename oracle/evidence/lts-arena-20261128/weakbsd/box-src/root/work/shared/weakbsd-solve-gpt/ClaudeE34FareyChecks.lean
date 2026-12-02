import ClaudeE34FareyData
import Mathlib
namespace E34ManinCertificate
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Boolean path-check at every residue. -/
def pathValid (a: Fin 136) : Bool :=
  if quadraticCharacter136 a.val = 0 then true
  else match pathWalk (1,0) (FareyPath a) with
    | none => false
    | some z => decide (z.1*136 = (a.val:ℤ)*z.2 ∧ z.2 ≠ 0)

/-- Boolean every edge encodes real PSL2Z gamma bottom row. -/
def bottomValid (a:Fin 136) : Bool :=
  (FareyPath a).all (fun e =>
    decide (projectiveVertices e.idx =
       canonicalProjectiveNat ((e.c%32).toNat) ((e.d%32).toNat)))

/-- Check each residue class as a *kernel-reduced computation*, no
untrusted interval samples or stop-at-first proxy. -/
theorem everyCharacterPathValid : (List.finRange 136).all pathValid = true := by
  decide +kernel

theorem everyEdgeBottomValid : (List.finRange 136).all bottomValid = true := by
  decide +kernel

#print axioms everyCharacterPathValid
#print axioms everyEdgeBottomValid
end E34ManinCertificate
