import Mathlib

/-! A locally nilpotent endomorphism makes a module over R[[X]]: on V with delta such that every x is killed
by some delta^(N+1), f . x := aeval delta (trunc_(N+1) f) x (any admissible N). This is the Lambda-module
structure on Sel_{p^infty}(E/Q_infty), T acting as gamma - 1 (locally nilpotent by I111b). -/

open Polynomial

section LocNil
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (δ : Module.End R V)

theorem aeval_comm_pow (P : R[X]) (k : ℕ) : aeval δ P * δ ^ k = δ ^ k * aeval δ P := by
  rw [show δ ^ k = aeval δ ((X : R[X]) ^ k) by simp, ← map_mul, ← map_mul, mul_comm]

/-- pointwise truncation: if delta^(N+1) kills x, a polynomial acts on x like its truncation. -/
theorem aeval_pt_trunc (P : R[X]) (x : V) (N : ℕ) (hx : (δ ^ (N + 1)) x = 0) :
    aeval δ P x = aeval δ (PowerSeries.trunc (N + 1) (P : PowerSeries R)) x := by
  have hdvd : (X : R[X]) ^ (N + 1) ∣ P - PowerSeries.trunc (N + 1) (P : PowerSeries R) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  have h := congrArg (fun F => aeval δ F x) hQ
  simp only [map_sub, LinearMap.sub_apply, map_mul, map_pow, aeval_X] at h
  rw [← aeval_comm_pow, Module.End.mul_apply, hx, map_zero, sub_eq_zero] at h
  exact h

/-- the delta-kill propagates through polynomials in delta. -/
theorem kill_aeval (P : R[X]) (x : V) (N : ℕ) (hx : (δ ^ (N + 1)) x = 0) :
    (δ ^ (N + 1)) (aeval δ P x) = 0 := by
  rw [← Module.End.mul_apply, ← aeval_comm_pow, Module.End.mul_apply, hx, map_zero]

/-- pointwise independence of the truncation degree. -/
theorem trunc_pt_indep (f : PowerSeries R) (x : V) {N N' : ℕ} (hx : (δ ^ (N + 1)) x = 0) (h : N ≤ N') :
    aeval δ (PowerSeries.trunc (N' + 1) f) x = aeval δ (PowerSeries.trunc (N + 1) f) x := by
  rw [aeval_pt_trunc δ _ x N hx, PowerSeries.trunc_trunc_of_le f (Nat.succ_le_succ h)]

/-- kills persist at higher degrees. -/
theorem kill_mono {x : V} {N M : ℕ} (hx : (δ ^ (N + 1)) x = 0) (h : N ≤ M) : (δ ^ (M + 1)) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show N + k + 1 = k + (N + 1) by ring, pow_add, Module.End.mul_apply, hx, map_zero]

/-- **the R[[X]]-module structure from a locally nilpotent endomorphism.** -/
noncomputable def locNilModule (hloc : ∀ x : V, ∃ N, (δ ^ (N + 1)) x = 0) : Module (PowerSeries R) V := by
  classical
  let nx : V → ℕ := fun x => Nat.find (hloc x)
  have hnx : ∀ x, (δ ^ (nx x + 1)) x = 0 := fun x => Nat.find_spec (hloc x)
  -- any admissible N computes the action
  have key : ∀ (f : PowerSeries R) (x : V) (N : ℕ), (δ ^ (N + 1)) x = 0 →
      aeval δ (PowerSeries.trunc (nx x + 1) f) x = aeval δ (PowerSeries.trunc (N + 1) f) x := by
    intro f x N hN
    rcases le_total (nx x) N with h | h
    · exact (trunc_pt_indep δ f x (hnx x) h).symm
    · exact trunc_pt_indep δ f x hN h
  exact
  { smul := fun f x => aeval δ (PowerSeries.trunc (nx x + 1) f) x
    one_smul := fun x => by
      show aeval δ (PowerSeries.trunc (nx x + 1) 1) x = x
      rw [PowerSeries.trunc_one, map_one, Module.End.one_apply]
    mul_smul := fun f g x => by
      show aeval δ (PowerSeries.trunc (nx x + 1) (f * g)) x =
        aeval δ (PowerSeries.trunc (nx (aeval δ (PowerSeries.trunc (nx x + 1) g) x) + 1) f)
          (aeval δ (PowerSeries.trunc (nx x + 1) g) x)
      rw [key f _ (nx x) (kill_aeval δ _ x (nx x) (hnx x)), ← PowerSeries.trunc_trunc_mul_trunc,
        ← Polynomial.coe_mul, ← aeval_pt_trunc δ _ x (nx x) (hnx x), map_mul, Module.End.mul_apply]
    smul_zero := fun f => by
      show aeval δ (PowerSeries.trunc (nx 0 + 1) f) 0 = 0
      exact map_zero _
    smul_add := fun f x y => by
      show aeval δ (PowerSeries.trunc (nx (x + y) + 1) f) (x + y) =
        aeval δ (PowerSeries.trunc (nx x + 1) f) x + aeval δ (PowerSeries.trunc (nx y + 1) f) y
      have hx' := kill_mono δ (hnx x) (le_max_left (nx x) (nx y))
      have hy' := kill_mono δ (hnx y) (le_max_right (nx x) (nx y))
      have hxy' : (δ ^ (max (nx x) (nx y) + 1)) (x + y) = 0 := by rw [map_add, hx', hy', add_zero]
      rw [key f (x + y) _ hxy', key f x _ hx', key f y _ hy', map_add]
    add_smul := fun f g x => by
      show aeval δ (PowerSeries.trunc (nx x + 1) (f + g)) x =
        aeval δ (PowerSeries.trunc (nx x + 1) f) x + aeval δ (PowerSeries.trunc (nx x + 1) g) x
      rw [map_add, map_add, LinearMap.add_apply]
    zero_smul := fun x => by
      show aeval δ (PowerSeries.trunc (nx x + 1) 0) x = 0
      rw [map_zero, map_zero, LinearMap.zero_apply] }


/-- **X acts as delta and constants act as scalars** in locNilModule. -/
theorem locNil_X_smul (hloc : ∀ x : V, ∃ N, (δ ^ (N + 1)) x = 0) (x : V) :
    letI := locNilModule δ hloc
    (PowerSeries.X : PowerSeries R) • x = δ x := by
  letI := locNilModule δ hloc
  classical
  obtain ⟨N, hN⟩ := hloc x
  have hN' : (δ ^ (N + 1 + 1)) x = 0 := kill_mono δ hN (Nat.le_succ N)
  show aeval δ (PowerSeries.trunc (Nat.find (hloc x) + 1) PowerSeries.X) x = δ x
  have hf := Nat.find_spec (hloc x)
  rw [← trunc_pt_indep δ PowerSeries.X x hf (Nat.le_succ (Nat.find (hloc x))),
    PowerSeries.trunc_X, aeval_X]

theorem locNil_C_smul (hloc : ∀ x : V, ∃ N, (δ ^ (N + 1)) x = 0) (r : R) (x : V) :
    letI := locNilModule δ hloc
    (PowerSeries.C r : PowerSeries R) • x = r • x := by
  letI := locNilModule δ hloc
  classical
  show aeval δ (PowerSeries.trunc (Nat.find (hloc x) + 1) (PowerSeries.C r)) x = r • x
  rw [PowerSeries.trunc_C, aeval_C, Module.algebraMap_end_apply]

end LocNil

#print axioms locNil_X_smul
#print axioms locNil_C_smul
