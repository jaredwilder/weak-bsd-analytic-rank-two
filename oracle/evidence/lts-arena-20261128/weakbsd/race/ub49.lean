import Mathlib
/-! /solve#6 step 7 kbk r1: THE HALVING FORMULA (kernel of the 2-descent map ⊇ ... the hard direction):
on y² = (X−e₁)(X−e₂)(X−e₃) with x − eᵢ = rᵢ², the point Q with x_Q = x + r₁r₂ + r₁r₃ + r₂r₃ and
y_Q = (r₁+r₂)(r₁+r₃)(r₂+r₃) satisfies x(2Q) = x. Coefficients written via eᵢ = x − rᵢ² so it is pure algebra. -/

theorem halving_x {F : Type*} [Field F] (x r1 r2 r3 : F)
    (hs : (r1 + r2) * (r1 + r3) * (r2 + r3) ≠ 0) (h2 : (2 : F) ≠ 0) :
    let e1 := x - r1 ^ 2; let e2 := x - r2 ^ 2; let e3 := x - r3 ^ 2
    let a2 := -(e1 + e2 + e3); let a4 := e1 * e2 + e1 * e3 + e2 * e3
    let xQ := x + r1 * r2 + r1 * r3 + r2 * r3
    let yQ := (r1 + r2) * (r1 + r3) * (r2 + r3)
    let ℓ := (3 * xQ ^ 2 + 2 * a2 * xQ + a4) / (2 * yQ)
    ℓ ^ 2 - a2 - xQ - xQ = x := by
  intro e1 e2 e3 a2 a4 xQ yQ ℓ
  have hl : ℓ = r1 + r2 + r3 := by
    simp only [ℓ]
    rw [div_eq_iff (mul_ne_zero h2 hs)]
    simp only [xQ, yQ, a2, a4, e1, e2, e3]
    ring
  rw [hl]
  simp only [xQ, a2, e1, e2, e3]
  ring

/-- and Q lies on the curve: y_Q² = (x_Q − e₁)(x_Q − e₂)(x_Q − e₃). -/
theorem halving_on_curve {F : Type*} [Field F] (x r1 r2 r3 : F) :
    let e1 := x - r1 ^ 2; let e2 := x - r2 ^ 2; let e3 := x - r3 ^ 2
    let xQ := x + r1 * r2 + r1 * r3 + r2 * r3
    ((r1 + r2) * (r1 + r3) * (r2 + r3)) ^ 2 = (xQ - e1) * (xQ - e2) * (xQ - e3) := by
  intro e1 e2 e3 xQ
  simp only [xQ, e1, e2, e3]
  ring

#print axioms halving_x
#print axioms halving_on_curve
