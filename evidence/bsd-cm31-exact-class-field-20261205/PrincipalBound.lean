import PrincipalQ
/-! Exact geometric tail bound for the principal CM q-series. -/
namespace BSDClass
open Complex PeriodPair EisensteinSeries ArithmeticFunction BSDCM
open scoped ArithmeticFunction
noncomputable section
set_option maxHeartbeats 8000000
theorem sigma_le (k n:ℕ) (hk:k≤5) (hn:0<n) : sigma k n≤n^6 := by
  rw [sigma_apply]
  calc
    _ ≤ ∑ _d ∈ n.divisors,n^5 := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1
      calc
        d^k ≤ n^k := Nat.pow_le_pow_left hd' _
        _ ≤ n^5 := Nat.pow_le_pow_right hn hk
    _ = n.divisors.card*n^5 := by simp
    _ ≤ n*n^5 := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
    _ = n^6 := by ring
theorem succ_le_pow (n:ℕ) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega
theorem sigma_geometric (k n:ℕ) (hk:k≤5) : sigma k (n+1)≤64^n := by
  calc
    _ ≤ (n+1)^6 := sigma_le k _ hk (by omega)
    _ ≤ (2^n)^6 := Nat.pow_le_pow_left (succ_le_pow n) _
    _ = 64^n := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
theorem qgeom : 64*q<1 := by linarith [q_small]
theorem tail_bound (k:ℕ) (hk:k≤5) :
    |S k+q|≤128*q^2 := by
  let f : ℕ→ℝ := fun n=>((sigma k (n+1):ℕ):ℝ)*(-q)^(n+1)
  have hn (n:ℕ) : ‖f n‖≤q*(64*q)^n := by
    unfold f
    rw [norm_mul,Real.norm_natCast,norm_pow,Real.norm_eq_abs,abs_neg,abs_of_pos q_pos,pow_succ,mul_pow]
    have h : ((sigma k (n+1):ℕ):ℝ)≤(64:ℝ)^n := by exact_mod_cast sigma_geometric k n hk
    calc
      _ ≤ (64:ℝ)^n*(q^n*q) := mul_le_mul_of_nonneg_right h (mul_nonneg (pow_nonneg q_pos.le _) q_pos.le)
      _ = _ := by ring
  have hs : Summable (fun n:ℕ=>q*(64*q)^n) := (summable_geometric_of_lt_one (mul_nonneg (by norm_num) q_pos.le) qgeom).mul_left q
  have hf : Summable f := Summable.of_norm_bounded hs hn
  have hS : S k=∑' n:ℕ,f n := by
    unfold S
    exact tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>((sigma k n:ℕ):ℝ)*(-q)^n)
  have h0:f 0= -q := by simp [f]
  rw [hS,hf.tsum_eq_zero_add,h0]
  have hcalc : -q+(∑' n:ℕ,f (n+1))+q=(∑' n:ℕ,f (n+1)) := by ring
  rw [hcalc]
  have hsn := (summable_nat_add_iff 1).mpr hf
  have hgn : Summable (fun n:ℕ=>q*(64*q)^(n+1)) := (summable_nat_add_iff 1).mpr hs
  have hle := Summable.tsum_le_tsum (fun n:ℕ=>hn (n+1)) hsn.norm hgn
  have hsum : (∑' n:ℕ,q*(64*q)^(n+1)) = 64*q^2/(1-64*q) := by
    calc
      _ = ∑' n:ℕ,(64*q^2)*(64*q)^n := tsum_congr fun n=>by rw [pow_succ]; ring
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (mul_nonneg (by norm_num) q_pos.le) qgeom]; ring
  rw [hsum] at hle
  have hb : 64*q^2/(1-64*q)≤128*q^2 := by
    apply (div_le_iff₀ (sub_pos.mpr qgeom)).mpr
    have H : 0≤q^2*(1-128*q) := mul_nonneg (sq_nonneg _) (by linarith [q_small])
    nlinarith
  exact (norm_tsum_le_tsum_norm hsn.norm).trans (hle.trans hb)
theorem series_bounds (k:ℕ) (hk:k≤5) : -2*q≤S k ∧ S k≤ -q/2 := by
  have h:=abs_le.mp (tail_bound k hk)
  have hq : 128*q^2≤q/2 := by
    have H : 0≤q*(1/2-128*q) := mul_nonneg q_pos.le (by linarith [q_small])
    linarith
  constructor <;> linarith [q_pos]
theorem g2_series : base.g₂ = (4/3:ℂ)*(Real.pi:ℂ)^4*(1+240*(S 3:ℂ)) := by
  unfold PeriodPair.g₂
  rw [G_series 4 (by decide) (by decide)]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,Nat.factorial_succ,Nat.factorial_zero]
  rw [riemannZeta_four]
  norm_num [mul_pow,Complex.I_pow_four]
  ring
theorem g3_series : base.g₃ = (8/27:ℂ)*(Real.pi:ℂ)^6*(1-504*(S 5:ℂ)) := by
  unfold PeriodPair.g₃
  rw [G_series 6 (by decide) (by decide)]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,Nat.factorial_succ,Nat.factorial_zero]
  rw [zeta6]
  norm_num [mul_pow,show Complex.I^6= -1 by rw [show (6:ℕ)=4+2 by decide,pow_add,Complex.I_pow_four,Complex.I_sq,one_mul]]
  ring
#print axioms tail_bound
#print axioms series_bounds
#print axioms g2_series
#print axioms g3_series
end
end BSDClass
