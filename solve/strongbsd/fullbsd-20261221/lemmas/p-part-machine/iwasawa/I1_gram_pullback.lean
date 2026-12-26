import Mathlib

/-- Brief section 6, identity (2), the duality-free half of isogeny invariance:
if a map psi sends a basis b of the Mordell-Weil lattice to A-coordinates in a basis b' of the target,
and scales the height pairing by d (h'(psi x, psi y) = d h(x, y)), then
d^r * det G = det(A)^2 * det G', i.e. Reg(E) * d^r = [M' : psi M]^2 * Reg(E'). -/
theorem gram_pullback {n : Type*} [Fintype n] [DecidableEq n]
    (G G' : Matrix n n ℚ) (A : Matrix n n ℤ) (d : ℚ)
    (h : d • G = (A.map (Int.cast : ℤ → ℚ)).transpose * G' * A.map (Int.cast : ℤ → ℚ)) :
    d ^ Fintype.card n * G.det = ((A.det : ℤ) : ℚ) ^ 2 * G'.det := by
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
  have h2 : (A.map (Int.cast : ℤ → ℚ)).det = ((A.det : ℤ) : ℚ) := by
    rw [show A.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix A from rfl, ← RingHom.map_det]
    rfl
  rw [h2] at h1
  rw [h1]
  ring

/-- The regulator form: with absolute values, Reg(E') * index^2 = d^r * Reg(E). -/
theorem regulator_pullback {n : Type*} [Fintype n] [DecidableEq n]
    (G G' : Matrix n n ℚ) (A : Matrix n n ℤ) (d : ℚ) (hd : 0 < d)
    (h : d • G = (A.map (Int.cast : ℤ → ℚ)).transpose * G' * A.map (Int.cast : ℤ → ℚ)) :
    d ^ Fintype.card n * |G.det| = ((A.det.natAbs : ℕ) : ℚ) ^ 2 * |G'.det| := by
  have := congrArg abs (gram_pullback G G' A d h)
  rw [abs_mul, abs_mul, abs_pow, abs_of_pos hd, abs_pow] at this
  rw [this]
  congr 1
  rw [Nat.cast_natAbs, Int.cast_abs]

#print axioms gram_pullback
#print axioms regulator_pullback
