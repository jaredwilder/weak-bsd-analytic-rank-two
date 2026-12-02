import Mathlib
/-! An Euler coefficient at a prime power depends only on that prime's factor. -/
namespace FearlessEuler
open ArithmeticFunction Filter

theorem off_prime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (G : PowerSeries ℤ) (hG : G.constantCoeff = 1) (k : ℕ) :
    ofPowerSeries q G (p^k) = (1:ArithmeticFunction ℤ) (p^k) := by
  rcases k with _ | k
  · simp [hG]
  have hpow : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)
  rw [ofPowerSeries_apply hq.one_lt, Function.extend_apply' _ _ _]
  · simp [one_apply_ne (ne_of_gt hpow)]
  · rintro ⟨j,hj⟩
    cases j with
    | zero => simp at hj; exact (ne_of_gt hpow) hj.symm
    | succ j =>
      have hd : q ∣ p^(k+1) := hj ▸ dvd_pow_self q (by omega)
      exact hne ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hd) |>.resolve_left hq.ne_one)

theorem mul_restriction (p : ℕ) (hp : p.Prime)
    (f f' g g' : ArithmeticFunction ℤ)
    (hf : ∀ k, f (p^k) = f' (p^k))
    (hg : ∀ k, g (p^k) = g' (p^k)) (k : ℕ) :
    (f*g) (p^k) = (f'*g') (p^k) := by
  rw [mul_apply,mul_apply]
  apply Finset.sum_congr rfl
  intro ij hij
  obtain ⟨i,hi,he⟩ := (Nat.mem_divisors_prime_pow hp k).mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hij)
  obtain ⟨j,hj,he'⟩ := (Nat.mem_divisors_prime_pow hp k).mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hij)
  rw [he,he',hf,hg]

theorem finite_product_off_prime {ι : Type*} (q : ι → ℕ)
    (G : ι → PowerSeries ℤ) (p : ℕ) (hp : p.Prime)
    (hq : ∀ i, (q i).Prime) (hG : ∀ i, (G i).constantCoeff = 1)
    (S : Finset ι) (hS : ∀ i ∈ S, q i ≠ p) :
    ∀ k, (∏ i ∈ S, ofPowerSeries (q i) (G i)) (p^k) =
      (1:ArithmeticFunction ℤ) (p^k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    intro k
    rw [Finset.prod_insert hi, ← one_mul (1:ArithmeticFunction ℤ)]
    apply mul_restriction p hp
    · exact off_prime p (q i) hp (hq i) (hS i (Finset.mem_insert_self i S)) (G i) (hG i)
    · exact ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))

theorem euler_at_prime {ι : Type*} (q : ι → ℕ) [Northcott q]
    (G : ι → PowerSeries ℤ) (hq : ∀ i, (q i).Prime)
    (hinj : Function.Injective q) (hG : ∀ i, (G i).constantCoeff = 1)
    (v : ι) (k : ℕ) :
    eulerProduct (fun i => ofPowerSeries (q i) (G i)) ((q v)^k) = (G v).coeff k := by
  classical
  have hev := tendsTo_eulerProduct_ofPowerSeries q G hG ((q v)^k)
  have he : ∀ᶠ S : Finset ι in atTop, v ∈ S := by
    filter_upwards [eventually_ge_atTop ({v}:Finset ι)] with S hS
    exact hS (Finset.mem_singleton_self v)
  obtain ⟨S,hS,hv⟩ := (hev.and he).exists
  rw [← hS, ← Finset.insert_erase hv, Finset.prod_insert (Finset.notMem_erase v S)]
  calc
    _ = (ofPowerSeries (q v) (G v) * 1) ((q v)^k) := by
      apply mul_restriction (q v) (hq v)
      · intro j; rfl
      · apply finite_product_off_prime q G (q v) (hq v) hq hG
        intro i hi h
        exact (Finset.mem_erase.mp hi).1 (hinj h)
    _ = _ := by rw [mul_one,ofPowerSeries_apply_pow (hq v).one_lt]

#print axioms off_prime
#print axioms mul_restriction
#print axioms finite_product_off_prime
#print axioms euler_at_prime
end FearlessEuler
