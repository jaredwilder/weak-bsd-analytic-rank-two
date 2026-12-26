import Mathlib

/-! gamma - 1 is nilpotent on a p^n-torsion module where gamma has p-power order: the reason
Lambda = Z_p[[T]] (T = gamma - 1) acts on p-power-torsion Galois modules such as Sel_{p^infty}(E/Q_infty)
through finite sums. -/

open Polynomial

/-- (X - 1)^(p^m) = X^(p^m) - 1 + p Q in Z[X] (Frobenius mod p). -/
theorem sub_one_pow_prime_pow (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    ∃ Q : ℤ[X], (X - 1) ^ (p ^ m) = X ^ (p ^ m) - 1 + C (p : ℤ) * Q := by
  have hchar : ((X - 1 : (ZMod p)[X]) ^ (p ^ m)) = X ^ (p ^ m) - 1 := by
    rw [sub_pow_char_pow, one_pow]
  have hmap : ((X - 1 : ℤ[X]) ^ (p ^ m) - (X ^ (p ^ m) - 1)).map (Int.castRingHom (ZMod p)) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, hchar, sub_self]
  have hdvd : C (p : ℤ) ∣ (X - 1 : ℤ[X]) ^ (p ^ m) - (X ^ (p ^ m) - 1) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun f => Polynomial.coeff f i) hmap
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  obtain ⟨Q, hQ⟩ := hdvd
  exact ⟨Q, by rw [← hQ]; ring⟩

/-- **gamma - 1 is nilpotent**: on an abelian group A killed by p^n, an endomorphism gamma with
gamma^(p^m) = 1 satisfies (gamma - 1)^(n p^m) = 0. -/
theorem gamma_sub_one_nilpotent (p : ℕ) [Fact p.Prime] {A : Type*} [AddCommGroup A] (n m : ℕ)
    (hkill : ∀ x : A, (p : ℤ) ^ n • x = 0) (γ : Module.End ℤ A) (hγ : γ ^ (p ^ m) = 1) :
    (γ - 1) ^ (n * p ^ m) = 0 := by
  obtain ⟨Q, hQ⟩ := sub_one_pow_prime_pow p m
  have h1 : (γ - 1) ^ (p ^ m) = (p : ℤ) • aeval γ Q := by
    have := congrArg (aeval γ) hQ
    simp only [map_pow, map_sub, aeval_X, map_one, map_add, map_mul, aeval_C, hγ, sub_self, zero_add,
      algebraMap_int_eq, eq_intCast] at this
    rw [this, map_intCast, ← zsmul_eq_mul]
  rw [mul_comm, pow_mul, h1, _root_.smul_pow]
  ext x
  rw [LinearMap.smul_apply, LinearMap.zero_apply, hkill]

#print axioms sub_one_pow_prime_pow
#print axioms gamma_sub_one_nilpotent
