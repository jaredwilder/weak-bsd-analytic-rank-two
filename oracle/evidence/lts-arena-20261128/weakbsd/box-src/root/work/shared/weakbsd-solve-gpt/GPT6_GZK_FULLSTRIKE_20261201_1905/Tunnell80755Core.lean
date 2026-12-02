import Mathlib
/-!
EXACT integer Tunnell representation count for n=80755=31*5*521.
A(n)=# integer triples 2x²+y²+8z²=n, B(n) analog with 32z².
The full triple count is reduced to a 2D sum over |x|,|z|,
with y=±sqrt(residual), and each of the 3 signs counted by
signWeight (0->1; positive->2). No floating-point operations.
The Waldspurger theorem linking A−2B to L(E_80755,1) is NOT here.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

def signWeight (k:ℕ) : ℕ := if k=0 then 1 else 2

def tunnellRow (n c z:ℕ) : ℕ :=
  ∑ x ∈ Finset.range (Nat.sqrt (n/2)+1),
    if h : c*z*z+2*x*x ≤ n then
      let d := n-(c*z*z+2*x*x)
      let y := Nat.sqrt d
      if y*y=d then signWeight x*signWeight z*signWeight y else 0
    else 0

def tunnellWeightedCount (n c:ℕ) : ℕ :=
  ∑ z ∈ Finset.range (Nat.sqrt (n/c)+1), tunnellRow n c z

theorem tunnell_pilot_A_row_zero : tunnellRow 80755 8 0 = 0 := by
  decide +kernel

theorem tunnell_pilot_A_row_one : tunnellRow 80755 8 1 = 8 := by
  decide +kernel

theorem tunnell_pilot_B_row_one : tunnellRow 80755 32 1 = 16 := by
  decide +kernel

#print axioms tunnell_pilot_A_row_zero
#print axioms tunnell_pilot_A_row_one
#print axioms tunnell_pilot_B_row_one
end GPT6GZKFullStrike
