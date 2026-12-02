import ActualCanonicalGap
/-! An explicit uniform cancellation bound for the actual congruent-number
duplication numerator and denominator. No approximate height constants. -/
namespace FearlessHeight
set_option maxHeartbeats 10000000

theorem duplication_common_divisor (a b n d:ℤ) (hab:IsCoprime a b)
    (hA:d∣(a^2+n^2*b^2)^2) (hB:d∣4*a*b*(a^2-n^2*b^2)) :
    d∣64*n^8 := by
  let u := a^2+n^2*b^2
  have hc : IsCoprime u b := by
    have hh : IsCoprime (a^2) b := hab.pow_left
    simpa [u,mul_assoc,pow_two,mul_comm,mul_left_comm] using hh.add_mul_right_left (n^2*b)
  have hc2 : IsCoprime (u^2) b := hc.pow_left
  have hd : IsCoprime d b := by
    obtain ⟨r,s,hrs⟩ := hc2
    obtain ⟨k,hk⟩ := hA
    refine ⟨r*k,s,?_⟩
    change u^2=d*k at hk
    rw [show r*k*d=r*(d*k) by ring,←hk]
    exact hrs
  have h1 : d∣b*(8*n^4*b^4-12*n^2*b^2*u) := by
    have h := dvd_sub (dvd_mul_of_dvd_right hB a) (dvd_mul_of_dvd_right hA (4*b))
    rw [show b*(8*n^4*b^4-12*n^2*b^2*u)=a*(4*a*b*(a^2-n^2*b^2))-(4*b)*(a^2+n^2*b^2)^2 by dsimp [u]; ring]
    exact h
  have h2 := hd.dvd_of_dvd_mul_left h1
  have h3 : d∣(8*n^4*b^4)^2 := by
    have hh := dvd_add (dvd_mul_of_dvd_left h2 (8*n^4*b^4+12*n^2*b^2*u))
      (dvd_mul_of_dvd_right hA ((12*n^2*b^2)^2))
    rw [show (8*n^4*b^4)^2=(8*n^4*b^4-12*n^2*b^2*u)*(8*n^4*b^4+12*n^2*b^2*u)+(12*n^2*b^2)^2*(a^2+n^2*b^2)^2 by dsimp [u]; ring]
    exact hh
  have h4 : d∣(64*n^8)*b^8 := by rw [←show (8*n^4*b^4)^2=(64*n^8)*b^8 by ring]; exact h3
  exact (hd.pow_right (n:=8)).dvd_of_dvd_mul_right h4

#print axioms duplication_common_divisor
end FearlessHeight
