import Roots
/-! An integral, all-prime local symmetric-square bridge. No modularity or BSD assumptions. -/
namespace CowboySymSquare
open Campaign3Inverse FearlessGlobalRecurrence
theorem square_recurrence {R : Type*} [CommRing R] (u : ℕ → R) (a b : R)
    (h : ∀ k, u (k+2) = a*u (k+1)-b*u k) (k : ℕ) :
    u (k+3)^2 = (a^2-b)*u (k+2)^2 - b*(a^2-b)*u (k+1)^2 + b^3*u k^2 := by
  rw [show k+3 = (k+1)+2 by omega, h (k+1), h k]
  ring

theorem elliptic_square_recurrence (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime) :
    E.LFunction (p^(k+3))^2 =
      (E.LFunction p^2-quadratic E p hp)*E.LFunction (p^(k+2))^2 -
      quadratic E p hp*(E.LFunction p^2-quadratic E p hp)*E.LFunction (p^(k+1))^2 +
      (quadratic E p hp)^3*E.LFunction (p^k)^2 :=
  square_recurrence (fun j => E.LFunction (p^j)) (E.LFunction p) (quadratic E p hp)
    (fun j => global_recurrence E p j hp) k

/-- At every prime, including bad ones, the symmetric-square local cubic polynomial
is (1-α²T)(1-αβT)(1-β²T). -/
theorem symmetric_square_polynomial {R : Type*} [CommRing R] (α β t : R) :
    (1-α^2*t)*(1-α*β*t)*(1-β^2*t) =
      1-((α+β)^2-α*β)*t+α*β*((α+β)^2-α*β)*t^2-(α*β)^3*t^3 := by ring

/-- The first symmetric-square coefficient a_p²-b_p. -/
noncomputable def symTrace (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) : ℤ :=
  E.LFunction p ^ 2 - quadratic E p hp

theorem symTrace_roots (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    ∃ α β : ℂ, α+β = (E.LFunction p:ℂ) ∧ α*β = (quadratic E p hp:ℂ) ∧
      (symTrace E p hp:ℂ) = α^2+α*β+β^2 ∧ ‖α‖ ≤ Real.sqrt p ∧ ‖β‖ ≤ Real.sqrt p := by
  obtain ⟨α,β,ha,hb,hα,hβ⟩ := elliptic_roots E p hp
  refine ⟨α,β,ha,hb,?_,hα,hβ⟩
  simp only [symTrace,Int.cast_sub,Int.cast_pow,← ha,← hb]
  ring

/-- Exact separation of the prime-square log coefficient into symmetric square and Tate terms. -/
theorem mangoldt_square_split (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    Mangoldt E (p^2) = Complex.log (p:ℂ) *
      ((symTrace E p hp:ℂ)-(quadratic E p hp:ℂ)) := by
  have h := mangoldt_prime_power E p 0 hp
  have hrec := global_recurrence E p 0 hp
  rw [pow_zero,(GPT62RationalEulerMult.elliptic_euler_mult E).map_one,pow_one,mul_one] at hrec
  rw [pow_zero,(GPT62RationalEulerMult.elliptic_euler_mult E).map_one] at h
  rw [show 0+2=2 by omega, hrec] at h
  simpa [symTrace, Int.cast_sub, Int.cast_mul, pow_two] using h

/-- Initial coefficients of the squared local series after multiplication by the cubic denominator. -/
theorem squared_numerator_one {R : Type*} [CommRing R] (a b : R) :
    a^2-(a^2-b) = b := by ring
theorem squared_numerator_two {R : Type*} [CommRing R] (a b : R) :
    (a^2-b)^2-(a^2-b)*a^2+b*(a^2-b) = 0 := by ring

#print axioms square_recurrence
#print axioms elliptic_square_recurrence
#print axioms symmetric_square_polynomial
#print axioms symTrace_roots
#print axioms mangoldt_square_split
#print axioms squared_numerator_one
#print axioms squared_numerator_two
end CowboySymSquare
