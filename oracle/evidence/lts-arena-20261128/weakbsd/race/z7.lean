import FormalConjectures.Millennium.BSD
/-! /solve#3 step 7 kbk r1: SPLIT-PRIME ALGEBRA CORE. T_k = Σ_{j≤k} x^j y^(k-j) (sum over the factorizations
π^j π̄^(k-j) of a split prime power) obeys the Hecke recursion T_{k+2} = (x+y) T_{k+1} - xy T_k. -/

def powSum {R : Type*} [CommRing R] (x y : R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i)

lemma powSum_succ {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    powSum x y (k + 1) = x ^ (k + 1) + y * powSum x y k := by
  unfold powSum
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have : k + 1 - i = (k - i) + 1 := by omega
  rw [this, pow_succ]
  ring

theorem powSum_rec {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    powSum x y (k + 2) = (x + y) * powSum x y (k + 1) - x * y * powSum x y k := by
  rw [powSum_succ x y (k + 1), powSum_succ x y k]
  ring

theorem powSum_zero {R : Type*} [CommRing R] (x y : R) : powSum x y 0 = 1 := by
  simp [powSum]

theorem powSum_one {R : Type*} [CommRing R] (x y : R) : powSum x y 1 = x + y := by
  simp [powSum, Finset.sum_range_succ]; ring

#print axioms powSum_rec
