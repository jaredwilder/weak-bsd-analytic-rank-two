import PrimePowerHasse
/-! Strengthen the actual all-curve coefficient bound from n^2 to 2n,
using the sharp prime-power Hasse bound and coprimality. -/
namespace FearlessLinearHasse
open scoped BigOperators
set_option maxHeartbeats 10000000

theorem small_two (k:ℕ) : (k+1:ℝ) ≤ (3/2:ℝ)*(Real.sqrt 2)^k := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have h1 : (4/3:ℝ)≤Real.sqrt 2 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp only [Nat.cast_one,pow_one]; linarith
  | more k hk hk1 =>
    push_cast
    rw [pow_add,hs]
    by_cases h:k=0
    · subst k
      norm_num
    · have hpos : (1:ℝ)≤k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
      linarith only [hk,hpos]

theorem small_three (k:ℕ) : (k+1:ℝ) ≤ (4/3:ℝ)*(Real.sqrt 3)^k := by
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have h1 : (3/2:ℝ)≤Real.sqrt 3 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp only [Nat.cast_one,pow_one]; linarith
  | more k hk hk1 =>
    push_cast
    rw [pow_add,hs]
    have hk0 : (0:ℝ)≤k := by positivity
    linarith only [hk,hk0]

theorem large_prime (p k:ℕ) (hp:4≤p) :
    (k+1:ℝ) ≤ (Real.sqrt (p:ℝ))^k := by
  have h : (4:ℝ)≤p := by exact_mod_cast hp
  have hs : (2:ℝ)≤Real.sqrt (p:ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num
    exact hp
  calc
    _ ≤ (2:ℝ)^k := by exact_mod_cast k.lt_two_pow_self.succ_le
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hs k

noncomputable def w (p n:ℕ) (x:ℝ) : ℝ := if p∣n then x else 1

theorem w_nonneg (p n:ℕ) (x:ℝ) (hx:0≤x) : 0≤w p n x := by
  unfold w
  split <;> positivity

theorem w_le (p n:ℕ) (x:ℝ) (hx:1≤x) : w p n x≤x := by
  unfold w
  split <;> linarith

theorem w_coprime (p a b:ℕ) (hp:p.Prime) (hab:a.Coprime b) (x:ℝ) :
    w p (a*b) x=w p a x*w p b x := by
  unfold w
  simp only [hp.dvd_mul]
  by_cases ha:p∣a <;> by_cases hb:p∣b
  · have hh := Nat.dvd_gcd ha hb
    rw [hab.gcd_eq_one] at hh
    exact False.elim (hp.not_dvd_one hh)
  · simp [ha,hb]
  · simp [ha,hb]
  · simp [ha,hb]

theorem w_prime_pow_ne (p q k:ℕ) (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (x:ℝ) : w p (q^k) x=1 := by
  unfold w
  apply if_neg
  intro hd
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))

theorem w_prime_pow_self (p k:ℕ) (hk:k≠0) (x:ℝ) : w p (p^k) x=x := by
  unfold w
  apply if_pos
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact ⟨p^j,by rw [pow_succ,mul_comm]⟩

noncomputable def weight (n:ℕ) : ℝ := w 2 n (3/2)*w 3 n (4/3)

theorem weight_nonneg (n:ℕ) : 0≤weight n :=
  mul_nonneg (w_nonneg _ _ _ (by norm_num)) (w_nonneg _ _ _ (by norm_num))

theorem weight_le_two (n:ℕ) : weight n≤2 := by
  unfold weight
  calc
    _ ≤ (3/2:ℝ)*(4/3) := mul_le_mul (w_le _ _ _ (by norm_num))
      (w_le _ _ _ (by norm_num)) (w_nonneg _ _ _ (by norm_num)) (by norm_num)
    _ = _ := by norm_num

theorem weight_mul (a b:ℕ) (h:a.Coprime b) :
    weight (a*b)=weight a*weight b := by
  unfold weight
  rw [w_coprime 2 a b (by decide) h,w_coprime 3 a b (by decide) h]
  ring

theorem local_weight (p k:ℕ) (hp:p.Prime) :
    (k+1:ℝ) ≤ weight (p^k)*(Real.sqrt (p:ℝ))^k := by
  by_cases hk:k=0
  · subst k
    norm_num [weight,w]
  · by_cases hp2:p=2
    · subst p
      unfold weight
      rw [w_prime_pow_self _ _ hk,w_prime_pow_ne 3 2 k (by decide) (by decide) (by decide),mul_one]
      simpa using small_two k
    · by_cases hp3:p=3
      · subst p
        unfold weight
        rw [w_prime_pow_self _ _ hk,w_prime_pow_ne 2 3 k (by decide) (by decide) (by decide),one_mul]
        simpa using small_three k
      · have h4 : 4≤p := by have := hp.two_le; omega
        unfold weight
        rw [w_prime_pow_ne 2 p k (by decide) hp (Ne.symm hp2),
          w_prime_pow_ne 3 p k (by decide) hp (Ne.symm hp3),one_mul,one_mul]
        exact large_prime p k h4

theorem prime_power_linear (E:WeierstrassCurve ℚ) (p k:ℕ) (hp:p.Prime) :
    |(E.LFunction (p^k):ℝ)| ≤ weight (p^k)*((p^k:ℕ):ℝ) := by
  apply (prime_power_hasse E p k hp).trans
  have hs : (Real.sqrt (p:ℝ))^2=p := Real.sq_sqrt (by positivity)
  calc
    _ ≤ weight (p^k)*(Real.sqrt (p:ℝ))^k*(Real.sqrt (p:ℝ))^k :=
      mul_le_mul_of_nonneg_right (local_weight p k hp) (by positivity)
    _ = _ := by
      rw [mul_assoc,←pow_add,←two_mul,pow_mul,hs,Nat.cast_pow]

theorem coefficient_weight_bound (E:WeierstrassCurve ℚ) (n:ℕ) :
    |(E.LFunction n:ℝ)|≤weight n*(n:ℝ) := by
  have hm := GPT62RationalEulerMult.elliptic_euler_mult E
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp => exact prime_power_linear E p k hp
  | coprime a b ha hb hcop hA hB =>
    rw [hm.map_mul_of_coprime hcop,Int.cast_mul,abs_mul,weight_mul a b hcop,Nat.cast_mul]
    calc
      _ ≤ (weight a*(a:ℝ))*(weight b*(b:ℝ)) :=
        mul_le_mul hA hB (abs_nonneg _) (mul_nonneg (weight_nonneg _) (by positivity))
      _ = _ := by ring

theorem all_curves_linear_coefficient (E:WeierstrassCurve ℚ) (n:ℕ) :
    |(E.LFunction n:ℝ)|≤2*(n:ℝ) :=
  (coefficient_weight_bound E n).trans (mul_le_mul_of_nonneg_right (weight_le_two n) (by positivity))

#print axioms small_two
#print axioms small_three
#print axioms large_prime
#print axioms weight_mul
#print axioms local_weight
#print axioms prime_power_linear
#print axioms coefficient_weight_bound
#print axioms all_curves_linear_coefficient
end FearlessLinearHasse
