import FormalConjectures.Millennium.BSD
import Mathlib
/-! Independent arithmetic growth and parity squeezing. -/
namespace GPTConsolidated
open Complex

theorem growth_rank_le {r a D S T : ℕ}
    (hD : 0 < D) (hS : 0 < S) (hST : S ≤ T)
    (h : (2^r * D) * T = 2^a * (D*S)) : r ≤ a := by
  by_contra hn
  have hp : 2^a < 2^r := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc : 2^a * (D*S) < 2^r * (D*S) :=
    Nat.mul_lt_mul_of_pos_right hp (Nat.mul_pos hD hS)
  have hb : 2^r * (D*S) ≤ (2^r * D)*T := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hST
  omega

theorem growth_rank_eq_iff_stabilization {r a D S T : ℕ}
    (hD : 0 < D) (hS : 0 < S)
    (h : (2^r * D) * T = 2^a * (D*S)) :
    r = a ↔ T = S := by
  constructor
  · intro he
    subst a
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) hD)
    simpa [Nat.mul_assoc] using h
  · intro he
    subst T
    have hh : 2^r * (D*S) = 2^a * (D*S) := by simpa [Nat.mul_assoc] using h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2)
      (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hD hS) hh)

theorem parity_squeeze {r a : ℕ}
    (hp : r % 2 = a % 2) (hl : r ≤ a+1) (hu : a ≤ r+1) :
    r = a := by omega

theorem rank_from_parity_jet
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasAnalyticContinuation E L)
    (a : ℕ)
    (ha : analyticOrderAt L 1 = a)
    (hp : Module.finrank ℤ E.Point % 2 = a % 2)
    (hl : Module.finrank ℤ E.Point ≤ a+1)
    (hu : a ≤ Module.finrank ℤ E.Point+1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have he := parity_squeeze hp hl hu
  refine ⟨L, hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, ha, he]
  rfl

#print axioms growth_rank_le
#print axioms growth_rank_eq_iff_stabilization
#print axioms parity_squeeze
#print axioms rank_from_parity_jet
end GPTConsolidated
