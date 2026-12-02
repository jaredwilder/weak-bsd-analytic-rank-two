import KummerFp
/-! The integral Kolyvagin derivative operator and its exact cyclic
norm identity. This is the actual group-ring calculation underlying
the descent of derived Heegner points modulo p. -/
namespace CrossCloseDerivative
open scoped BigOperators
open CrossCloseKummerFp
variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]

def norm (σ : G) (m : ℕ) (P : A) : A :=
  ∑ i ∈ Finset.range m, (σ^i) • P

def shiftedNorm (σ : G) (m : ℕ) (P : A) : A :=
  ∑ i ∈ Finset.range m, (σ^(i+1)) • P

def derivative (σ : G) (m : ℕ) (P : A) : A :=
  ∑ i ∈ Finset.range m, i • ((σ^i) • P)

theorem shifted_norm (σ : G) (m : ℕ) (P : A) :
    shiftedNorm σ m P + P = norm σ m P + (σ^m) • P := by
  induction m with
  | zero => simp [shiftedNorm,norm]
  | succ m ih =>
    simp only [shiftedNorm, norm, Finset.sum_range_succ] at ih ⊢
    calc
      _ = ((∑ i ∈ Finset.range m, σ^(i+1) • P) + P) + σ^(m+1) • P := by abel
      _ = _ := by rw [ih]

theorem derivative_shift (σ : G) (m : ℕ) (P : A) :
    σ • derivative σ m P - derivative σ m P =
      m • ((σ^m) • P) - shiftedNorm σ m P := by
  induction m with
  | zero => simp [derivative,shiftedNorm]
  | succ m ih =>
    simp only [derivative,shiftedNorm,Finset.sum_range_succ] at ih ⊢
    rw [smul_add,action_nsmul,← mul_smul,← pow_succ',succ_nsmul]
    calc
      _ = (σ • (∑ i ∈ Finset.range m, i • σ^i • P) -
             (∑ i ∈ Finset.range m, i • σ^i • P)) +
           m • (σ^(m+1) • P) - m • (σ^m • P) := by abel
      _ = _ := by rw [ih]; abel

theorem derivative_cyclic (σ : G) (m : ℕ) (P : A) (h : (σ^m) • P = P) :
    σ • derivative σ m P - derivative σ m P = m • P - norm σ m P := by
  rw [derivative_shift,h]
  have hn := shifted_norm σ m P
  rw [h] at hn
  rw [add_right_cancel hn]

/-- At a Kolyvagin prime, p divides the cyclic extension degree m and
the Hecke eigenvalue a. Under the genuine norm relation N(P)=a Q,
the derived point is invariant modulo p. Signed a allowed. -/
theorem derivative_invariant_mod (σ : G) (m p : ℕ) (P Q : A) (a : ℤ)
    (hcyc : (σ^m) • P = P)
    (hnorm : norm σ m P = a • Q)
    (hm : p ∣ m) (ha : (p : ℤ) ∣ a) :
    ∃ R : A, σ • derivative σ m P - derivative σ m P = p • R := by
  obtain ⟨u,hu⟩ := hm
  obtain ⟨v,hv⟩ := ha
  refine ⟨u • P-v • Q,?_⟩
  rw [derivative_cyclic σ m P hcyc,hnorm,hu,hv,nsmul_sub,mul_nsmul,mul_zsmul]
  simp only [natCast_zsmul]
  have he : u • (p • P) = p • (u • P) := by
    rw [← mul_nsmul, Nat.mul_comm, mul_nsmul]
  rw [he]

theorem invariant_powers (σ : G) (p : ℕ) (D : A)
    (h : ∃ R : A, σ • D-D = p • R) :
    ∀ n : ℕ, ∃ R : A, (σ^n) • D-D = p • R := by
  intro n
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR⟩ := h
    obtain ⟨U,hU⟩ := ih
    refine ⟨σ • U+R,?_⟩
    rw [pow_succ',mul_smul,nsmul_add,← action_nsmul,← hU,← hR,smul_sub]
    abel

#print axioms derivative_cyclic
#print axioms derivative_invariant_mod
#print axioms invariant_powers
end CrossCloseDerivative
