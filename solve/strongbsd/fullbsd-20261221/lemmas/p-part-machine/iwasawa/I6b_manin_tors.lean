import Mathlib

/-- Shot 3 (1): the matrix (a k ; cN l) of det 1 sending the cusp 0 to k/l. -/
def maninMatrix (N ℓ k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![Nat.gcdA ℓ (k * N), (k : ℤ); -(Nat.gcdB ℓ (k * N)) * (N : ℤ), (ℓ : ℤ)]

theorem maninMatrix_det {N ℓ k : ℕ} (h : Nat.Coprime ℓ (k * N)) :
    (maninMatrix N ℓ k).det = 1 := by
  have hg := Nat.gcd_eq_gcd_ab ℓ (k * N)
  rw [h.gcd_eq_one] at hg
  rw [Matrix.det_fin_two]
  simp only [maninMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  push_cast at hg
  linear_combination -hg

theorem maninMatrix_det' {N ℓ k : ℕ} (h : Nat.Coprime ℓ (k * N)) :
    (maninMatrix N ℓ k).det = 1 := by
  have hg := Nat.gcd_eq_gcd_ab ℓ (k * N)
  rw [h.gcd_eq_one] at hg
  simp [maninMatrix, Matrix.det_fin_two] at hg ⊢
  linear_combination -hg

theorem maninMatrix_lower_left_dvd (N ℓ k : ℕ) : (N : ℤ) ∣ (maninMatrix N ℓ k) 1 0 := by
  simp [maninMatrix]

theorem maninMatrix_apply_zero {N ℓ k : ℕ} (hℓ : (ℓ : ℚ) ≠ 0) :
    (((maninMatrix N ℓ k) 0 0 : ℚ) * 0 + (maninMatrix N ℓ k) 0 1) /
      (((maninMatrix N ℓ k) 1 0 : ℚ) * 0 + (maninMatrix N ℓ k) 1 1) = (k : ℚ) / ℓ := by
  simp [maninMatrix]

/-- Shot 2, Lemma 2a step 1: with psihat o psi = [d], d > 0, psi x is torsion iff x is. -/
theorem tors_iff_of_isogeny {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (ψ : G →+ G') (ψh : G' →+ G) (d : ℕ) (hd : 0 < d) (h : ∀ x, ψh (ψ x) = d • x) (x : G) :
    IsOfFinAddOrder (ψ x) ↔ IsOfFinAddOrder x := by
  constructor
  · intro hx
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n * d, Nat.mul_pos hn hd, ?_⟩
    have h0 : ψh (n • ψ x) = 0 := by rw [hnx, map_zero]
    rw [map_nsmul, h, smul_smul] at h0
    exact h0
  · intro hx
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, hnx, map_zero]⟩

/-- step 1 corollary: ker psi lies in torsion. -/
theorem ker_le_tors {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (ψ : G →+ G') (ψh : G' →+ G) (d : ℕ) (hd : 0 < d) (h : ∀ x, ψh (ψ x) = d • x) :
    ψ.ker ≤ AddCommGroup.torsion G := by
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx
  have : IsOfFinAddOrder (ψ x) := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, by rw [hx, smul_zero]⟩
  exact (tors_iff_of_isogeny ψ ψh d hd h x).mp this

#print axioms maninMatrix_det
#print axioms maninMatrix_det'
#print axioms maninMatrix_apply_zero
#print axioms tors_iff_of_isogeny
#print axioms ker_le_tors
