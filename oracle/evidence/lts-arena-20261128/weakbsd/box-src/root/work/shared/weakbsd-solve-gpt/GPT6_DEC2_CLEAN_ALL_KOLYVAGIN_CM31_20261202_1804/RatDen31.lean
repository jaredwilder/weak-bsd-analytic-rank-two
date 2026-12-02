import TrueCM31TraceNorm
import Mathlib
/-! True number-theoretic denominator lemma for squarefree p=31. -/
namespace GPT6CM31TrueMaximalOrderBridge
set_option maxHeartbeats 100000000

/-- The arithmetic obstruction: a rational q with 31q² integral must itself
be an integer, since its reduced denominator squared would divide 31. -/
theorem rational_31_square_integral_forces_integer (q:ℚ)
   (h : ∃ k:ℤ, (k:ℚ)=31*q^2) :
   ∃ t:ℤ, (t:ℚ)=q := by
  obtain ⟨k,hk⟩ := h
  have hq : q^2=(k:ℚ)/(31:ℚ) := by
    linear_combination (-1/31:ℚ)*hk
  have hdq : (q^2).den ∣31 := by
    rw [hq]
    have hh : (((Rat.divInt k (31:ℤ)).den : ℤ) ∣ (31:ℤ)) := Rat.den_dvd k 31
    have hhNat : (Rat.divInt k (31:ℤ)).den ∣ (31:ℕ) := by exact_mod_cast hh
    simpa [Rat.divInt_eq_div] using hhNat
  rw [Rat.den_pow] at hdq
  obtain h1|h31 := Nat.Prime.eq_one_or_self_of_dvd
       (by decide : Nat.Prime 31) (q.den^2) hdq
  · have hden : q.den=1 := by
      nlinarith [Rat.den_pos q]
    exact ⟨q.num,(Rat.den_eq_one_iff q).mp hden⟩
  · have hdenpos := Rat.den_pos q
    have hdenlt : q.den<6 := by nlinarith
    interval_cases q.den <;> norm_num at h31
#print axioms rational_31_square_integral_forces_integer
end GPT6CM31TrueMaximalOrderBridge
