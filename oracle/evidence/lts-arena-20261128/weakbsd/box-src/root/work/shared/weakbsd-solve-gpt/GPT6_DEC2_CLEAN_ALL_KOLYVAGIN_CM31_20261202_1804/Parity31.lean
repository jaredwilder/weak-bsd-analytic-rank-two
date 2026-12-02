import RatDen31
import Mathlib
/-! True integer parity forced by trace/norm in discriminant -31. -/
namespace GPT6CM31TrueMaximalOrderBridge
set_option maxHeartbeats 100000000

theorem int_parity_discriminant31 (m t n:ℤ)
    (h:m^2+31*t^2=4*n) : 2∣m-t := by
  have hmrem : m%2=0 ∨ m%2=1 := by omega
  have htrem : t%2=0 ∨ t%2=1 := by omega
  rcases hmrem with hm0|hm1
  · rcases htrem with ht0|ht1
    · refine ⟨m/2-t/2, ?_⟩
      omega
    · have hmx : m=2*(m/2) := by omega
      have htx : t=2*(t/2)+1 := by omega
      have hdiv : (4:ℤ)∣31 := by
        refine ⟨n-(m/2)^2-31*(t/2)^2-31*(t/2),?_⟩
        rw [hmx,htx] at h
        nlinarith [h]
      norm_num at hdiv
  · rcases htrem with ht0|ht1
    · have hmx : m=2*(m/2)+1 := by omega
      have htx : t=2*(t/2) := by omega
      have hdiv : (4:ℤ)∣1 := by
        refine ⟨n-(m/2)^2-(m/2)-31*(t/2)^2,?_⟩
        rw [hmx,htx] at h
        nlinarith [h]
      norm_num at hdiv
    · refine ⟨m/2-t/2,?_⟩
      omega
#print axioms int_parity_discriminant31
end GPT6CM31TrueMaximalOrderBridge
