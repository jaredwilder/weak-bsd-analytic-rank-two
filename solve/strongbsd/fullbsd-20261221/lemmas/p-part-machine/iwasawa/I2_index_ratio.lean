import Mathlib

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

/-- psi-hat o psi = [d] on the free part: the two lattice indices multiply to d^r. -/
theorem index_product {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℤ) (d : ℤ) (h : B * A = d • (1 : Matrix n n ℤ)) :
    A.det * B.det = d ^ Fintype.card n := by
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h1
  rw [mul_comm]
  exact h1

/-- Brief section 6 identity (2), regulator part, symmetric form:
Reg(E) * [M : psihat M'] = Reg(E') * [M' : psi M]. -/
theorem regulator_ratio {n : Type*} [Fintype n] [DecidableEq n]
    (G G' : Matrix n n ℚ) (A B : Matrix n n ℤ) (d : ℕ) (hd : 0 < d)
    (h : (d : ℚ) • G = (A.map (Int.cast : ℤ → ℚ)).transpose * G' * A.map (Int.cast : ℤ → ℚ))
    (hBA : B * A = (d : ℤ) • (1 : Matrix n n ℤ)) :
    |G.det| * ((B.det.natAbs : ℕ) : ℚ) = |G'.det| * ((A.det.natAbs : ℕ) : ℚ) := by
  have hg := gram_pullback G G' A (d : ℚ) h
  have hi := index_product A B (d : ℤ) hBA
  have hiQ : ((A.det.natAbs : ℕ) : ℚ) * ((B.det.natAbs : ℕ) : ℚ) = (d : ℚ) ^ Fintype.card n := by
    have := congrArg (fun z : ℤ => ((z.natAbs : ℕ) : ℚ)) hi
    simp only [Int.natAbs_mul, Int.natAbs_pow, Nat.cast_mul, Nat.cast_pow, Int.natAbs_natCast] at this
    exact this
  have hgabs : (d : ℚ) ^ Fintype.card n * |G.det| = ((A.det.natAbs : ℕ) : ℚ) ^ 2 * |G'.det| := by
    have := congrArg abs hg
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by exact_mod_cast hd : (0 : ℚ) < d)] at this
    rw [this, Nat.cast_natAbs, Int.cast_abs]
  have hA0 : ((A.det.natAbs : ℕ) : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hiQ
    exact (pow_ne_zero _ (by exact_mod_cast hd.ne' : (d : ℚ) ≠ 0)) hiQ.symm
  apply mul_left_cancel₀ hA0
  rw [← hiQ] at hgabs
  linear_combination hgabs

#print axioms index_product
#print axioms regulator_ratio
