import Mathlib

/-! Evaluating power series at a nilpotent element: for delta in an R-algebra A with delta^(N+1) = 0,
f |-> aeval delta (trunc_(N+1) f) is a ring homomorphism R[[X]] -> A sending X to delta. With
A = End(V) this makes any module with a nilpotent endomorphism T a Lambda-module - the Lambda-structure on
each p^n-torsion layer of a Selmer group (I111b: T = gamma - 1 is nilpotent there). -/

open Polynomial

section NilEval
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (δ : A) (N : ℕ) (hN : δ ^ (N + 1) = 0)

include hN in
theorem aeval_eq_aeval_trunc (P : R[X]) :
    aeval δ P = aeval δ (PowerSeries.trunc (N + 1) (P : PowerSeries R)) := by
  have hdvd : (X : R[X]) ^ (N + 1) ∣ P - PowerSeries.trunc (N + 1) (P : PowerSeries R) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  have := congrArg (aeval δ) hQ
  rw [map_sub, map_mul, map_pow, aeval_X, hN, zero_mul, sub_eq_zero] at this
  exact this

/-- **evaluation of power series at a nilpotent element**. -/
noncomputable def nilEval : PowerSeries R →+* A where
  toFun f := aeval δ (PowerSeries.trunc (N + 1) f)
  map_one' := by rw [PowerSeries.trunc_one, map_one]
  map_mul' f g := by
    show aeval δ (PowerSeries.trunc (N + 1) (f * g)) =
      aeval δ (PowerSeries.trunc (N + 1) f) * aeval δ (PowerSeries.trunc (N + 1) g)
    rw [← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul, ← aeval_eq_aeval_trunc δ N hN, map_mul]
  map_zero' := by simp
  map_add' f g := by
    show aeval δ (PowerSeries.trunc (N + 1) (f + g)) =
      aeval δ (PowerSeries.trunc (N + 1) f) + aeval δ (PowerSeries.trunc (N + 1) g)
    rw [map_add, map_add]

/-- **X acts as delta**. -/
theorem nilEval_X : nilEval (R := R) δ N hN PowerSeries.X = δ := by
  cases N with
  | zero =>
    show aeval δ (PowerSeries.trunc 1 (PowerSeries.X : PowerSeries R)) = δ
    have h0 : δ = 0 := by simpa using hN
    have : PowerSeries.trunc 1 (PowerSeries.X : PowerSeries R) = 0 := by
      ext d
      rw [PowerSeries.coeff_trunc, Polynomial.coeff_zero]
      split_ifs with h
      · rw [Nat.lt_one_iff.mp h, PowerSeries.coeff_zero_X]
      · rfl
    rw [this, map_zero, h0]
  | succ n =>
    show aeval δ (PowerSeries.trunc (n + 2) (PowerSeries.X : PowerSeries R)) = δ
    rw [PowerSeries.trunc_X, aeval_X]

theorem nilEval_C (r : R) : nilEval δ N hN (PowerSeries.C r) = algebraMap R A r := by
  show aeval δ (PowerSeries.trunc (N + 1) (PowerSeries.C r)) = _
  rw [PowerSeries.trunc_C, aeval_C]


include hN in
/-- **independence of the truncation degree**: if delta^(N+1) = 0 and N <= N', evaluating at delta through
trunc_(N'+1) or trunc_(N+1) gives the same answer. -/
theorem aeval_trunc_indep {N' : ℕ} (hNN : N ≤ N') (f : PowerSeries R) :
    aeval δ (PowerSeries.trunc (N' + 1) f) = aeval δ (PowerSeries.trunc (N + 1) f) := by
  rw [aeval_eq_aeval_trunc δ N hN (PowerSeries.trunc (N' + 1) f),
    PowerSeries.trunc_trunc_of_le f (Nat.succ_le_succ hNN)]

/-- the nilpotent evaluations at two admissible degrees agree. -/
theorem nilEval_indep {N' : ℕ} (hN' : δ ^ (N' + 1) = 0) (hNN : N ≤ N') (f : PowerSeries R) :
    nilEval δ N' hN' f = nilEval δ N hN f :=
  aeval_trunc_indep δ N hN hNN f

end NilEval

/-- **compatibility with restriction**: on a delta-stable submodule W of V (delta nilpotent on V), the
power-series action restricts - evaluating on V and then restricting equals evaluating the restricted
endomorphism (here: f acting on w in W is a combination of delta^k w, all in W). -/
theorem nilEval_apply_mem {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (δ : Module.End R V) (N : ℕ) (hN : δ ^ (N + 1) = 0) (W : Submodule R V)
    (hW : ∀ w ∈ W, δ w ∈ W) (f : PowerSeries R) (w : V) (hw : w ∈ W) :
    nilEval δ N hN f w ∈ W := by
  show aeval δ (PowerSeries.trunc (N + 1) f) w ∈ W
  have hpow : ∀ k, ∀ v ∈ W, (δ ^ k) v ∈ W := by
    intro k
    induction k with
    | zero => intro v hv; simpa using hv
    | succ k ih => intro v hv; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hW v hv)
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun k _ => by
    rw [LinearMap.smul_apply]; exact W.smul_mem _ (hpow k w hw)

#print axioms nilEval_indep
#print axioms nilEval_apply_mem
