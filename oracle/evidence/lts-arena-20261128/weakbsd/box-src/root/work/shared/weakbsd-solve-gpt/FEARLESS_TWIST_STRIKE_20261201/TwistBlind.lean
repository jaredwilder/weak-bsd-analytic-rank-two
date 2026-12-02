import PeerIntegration
import CMClassRelease
import ZeroFreeComplexTime2
import FearlessE41Close
/-! Genuine rank separation inside a common unramified squared spectrum. -/
namespace FearlessTwist
open FearlessSquarefreeAnalytic FearlessSquarefreeCoeff
set_option maxHeartbeats 10000000

theorem twist_square (n m:ℕ) (h4:n%4=1) (hs:Squarefree n)
    (h3:¬3∣n) (hm:m≠0) (hc:m.Coprime n) :
    (W n).LFunction m ^ 2 = E32Q.LFunction m ^ 2 := by
  rw [En_family_coeff_sqfree n h4 hs h3 m hm,mul_pow]
  have h : (m:ℤ).gcd (n:ℤ)=1 := by rw [Int.gcd_natCast_natCast]; exact hc.gcd_eq_one
  have hj : (χJ n m)^2=1 := jacobiSym.sq_one h
  rw [hj,one_mul]

theorem same_square (n k m:ℕ) (h4:n%4=1) (h4':k%4=1)
    (hs:Squarefree n) (hs':Squarefree k) (h3:¬3∣n) (h3':¬3∣k)
    (hm:m≠0) (hc:m.Coprime n) (hc':m.Coprime k) :
    (W n).LFunction m ^ 2 = (W k).LFunction m ^ 2 :=
  (twist_square n m h4 hs h3 hm hc).trans (twist_square k m h4' hs' h3' hm hc').symm

theorem rank41 : Module.finrank ℤ (W 41).toAffine.Point=2 := by
  exact FearlessE41Close.rank_two

theorem rank2605 : Module.finrank ℤ (W 2605).toAffine.Point=3 :=
  FearlessClose2605Final.rank_exact

theorem same_unramified_squares_41_2605 (m:ℕ) (hm:m≠0)
    (h41:m.Coprime 41) (h2605:m.Coprime 2605) :
    (W 41).LFunction m ^ 2 = (W 2605).LFunction m ^ 2 :=
  same_square 41 2605 m (by decide) (by decide)
    (Nat.Prime.squarefree (by decide : Nat.Prime 41)) FearlessClose2605Final.squarefree_2605
    (by decide) (by decide) hm h41 h2605

theorem same_square_distinct_rank :
    (∀ m:ℕ, m≠0 → m.Coprime 41 → m.Coprime 2605 →
        (W 41).LFunction m ^ 2 = (W 2605).LFunction m ^ 2) ∧
      Module.finrank ℤ (W 41).toAffine.Point ≠
        Module.finrank ℤ (W 2605).toAffine.Point := by
  refine ⟨same_unramified_squares_41_2605,?_⟩
  rw [rank41,rank2605]
  decide

#print axioms twist_square
#print axioms same_square
#print axioms rank41
#print axioms same_unramified_squares_41_2605
#print axioms same_square_distinct_rank
#print axioms GPT6CMClass31.primeClass3_order_eq_three
#print axioms GPT6ComplexZeroFree.actual_elliptic_complex_time_heat_zero_free_ct_two
end FearlessTwist
