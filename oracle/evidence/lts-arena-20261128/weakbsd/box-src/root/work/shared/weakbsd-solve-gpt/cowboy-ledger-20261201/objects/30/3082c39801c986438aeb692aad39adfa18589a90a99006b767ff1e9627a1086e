import FearlessTail
import FearlessGlobal
import Mathlib
/-! Rigorous tail control for the first q-primitive and a hostile rank-two example. -/
namespace FearlessPrimitive
open scoped BigOperators
noncomputable def a (E : WeierstrassCurve ℚ) (n : ℕ) : ℝ := (E.LFunction n:ℝ)/(n:ℝ)
noncomputable def primitive (E : WeierstrassCurve ℚ) (q : ℝ) : ℝ := ∑' n : ℕ, a E n*q^n
noncomputable def qPrefix (E : WeierstrassCurve ℚ) (q : ℝ) : ℝ :=
  ∑ n ∈ Finset.range 65, a E n*q^n

theorem primitive_bound (E : WeierstrassCurve ℚ) (n : ℕ) :
    |a E n| ≤ (n:ℝ)^2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a]
  unfold a
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact (div_le_self (abs_nonneg _) hn1).trans (FearlessGlobal.elliptic_coefficient_bound E n)

theorem primitive_tail (E : WeierstrassCurve ℚ) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 4/5) :
    |primitive E q-qPrefix E q| ≤ 6*65^2*q^65 := by
  let f : ℕ → ℝ := fun n => a E n * q^n
  have ha : ∀ n ≥ 65, |a E n| ≤ (n:ℝ)^2 := fun n _ => primitive_bound E n
  have ht := FearlessTail.bounded_fourier_tail (a E) q hq hq' ha
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5/6)
    (by norm_num : (5/6:ℝ)<1)).mul_left (65^2*q^65)
  have hdom (k : ℕ) : ‖f (k+65)‖ ≤ 65^2*q^65*(5/6:ℝ)^k := by
    rw [show k+65=65+k by omega]
    change ‖a E (65+k)*q^(65+k)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hq _)]
    exact (mul_le_mul_of_nonneg_right (ha _ (by omega)) (pow_nonneg hq _)).trans
      (FearlessTail.term_majorant q hq hq' k)
  have hs : Summable (fun k : ℕ => f (k+65)) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hg).of_norm
  have hs' : Summable f := (summable_nat_add_iff 65).mp hs
  have he := hs'.sum_add_tsum_nat_add 65
  change qPrefix E q + (∑' k : ℕ, f (k+65)) = primitive E q at he
  rw [← he,add_sub_cancel_left]
  simpa only [f,Nat.add_comm] using ht

def coeff9647 : List ℚ :=
  [1,-1,-1/3,1/2,-4/5,1/3,-5/7,0,-2/9,4/5,1/11,-1/6,-4/13,5/7,4/15,-1/4,
   8/17,2/9,-2/19,-2/5,5/21,-1/11,0,0,11/25,4/13,5/27,-5/14,2/29,-4/15,-3/31,1/4,
   -1/33,-8/17,4/7,-1/9,-9/37,2/19,4/39,0,-6/41,-5/21,7/43,1/22,8/45,0,6/47,1/12,
   18/49,-11/25,-8/51,-2/13,-11/53,-5/27,-4/55,0,2/57,-2/29,8/59,2/15,-6/61,3/31,10/63,-1/8]
def poly9647 (q : ℚ) : ℚ := coeff9647.foldr (fun a z => (z+a)*q) 0
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem pos_margin : 6*65^2*(3/4:ℚ)^65 < poly9647 (3/4) := by
  norm_num [poly9647,coeff9647,List.foldr]
theorem neg_margin : poly9647 (4/5) < -6*65^2*(4/5:ℚ)^65 := by
  norm_num [poly9647,coeff9647,List.foldr]

theorem primitive_sign_change (E : WeierstrassCurve ℚ)
    (hl : qPrefix E (3/4) = (poly9647 (3/4):ℝ))
    (hr : qPrefix E (4/5) = (poly9647 (4/5):ℝ)) :
    0 < primitive E (3/4) ∧ primitive E (4/5) < 0 := by
  have hlo := (abs_le.mp (primitive_tail E (3/4) (by norm_num) (by norm_num))).1
  have hhi := (abs_le.mp (primitive_tail E (4/5) (by norm_num) (by norm_num))).2
  rw [hl] at hlo
  rw [hr] at hhi
  have hp := (Rat.cast_lt (K := ℝ)).mpr pos_margin
  have hn := (Rat.cast_lt (K := ℝ)).mpr neg_margin
  push_cast at hp hn
  exact ⟨by linarith, by linarith⟩

#print axioms primitive_bound
#print axioms primitive_tail
#print axioms pos_margin
#print axioms neg_margin
#print axioms primitive_sign_change
end FearlessPrimitive
