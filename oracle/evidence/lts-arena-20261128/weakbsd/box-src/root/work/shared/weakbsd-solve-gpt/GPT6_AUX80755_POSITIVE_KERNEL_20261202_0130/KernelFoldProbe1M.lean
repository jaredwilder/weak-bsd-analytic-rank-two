import Mathlib
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def checksumAux : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => checksumAux n (acc + n % 97)
private def checksum (n:Nat) := checksumAux n 0
example : checksum 1000000 = 47999055 := by decide +kernel
