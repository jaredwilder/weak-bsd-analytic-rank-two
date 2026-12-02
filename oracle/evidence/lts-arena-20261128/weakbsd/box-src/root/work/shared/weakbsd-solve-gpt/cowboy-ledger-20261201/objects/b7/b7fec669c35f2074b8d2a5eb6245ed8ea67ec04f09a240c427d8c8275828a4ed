import GPTConsolidatedNormalization

/-! Positive and negative controls for the arithmetic growth, parity and analytic order bridges. -/
namespace GPTConsolidatedControls
open Complex

theorem finite_rank_control : Module.rank ℤ (ZMod 2) = 0 :=
  GPTConsolidated.finite_rank_zero _

theorem free_rank_control : GPTConsolidatedDirect.freeDescent ℤ 2 = 2 := by
  rw [GPTConsolidatedDirect.free_descent_card]
  simp

theorem exact_stationary_control (r n : ℕ) :
    2^(r*(n+1))*1 = 2^r*(2^(r*n)*1) := by
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  simp [Nat.mul_comm]

theorem doubled_growth_negative_control (n : ℕ) :
    (1:ℕ)*2^(n+1) = 2^1*(1*2^n) := by
  simp [pow_succ, Nat.mul_comm]

theorem quadrupled_growth_negative_control (n : ℕ) :
    (1:ℕ)*4^(n+1) = 2^2*(1*4^n) := by
  simp [pow_succ, Nat.mul_comm]

theorem parity_alone_negative_control :
    ∃ r a : ℕ, r % 2 = a % 2 ∧ r < a := by
  exact ⟨0,2,by decide,by decide⟩

theorem parity_growth_positive_control :
    ∃ k : ℕ, (1:ℕ) < 4^k := ⟨1,by decide⟩

theorem one_dimensional_control (N : ℕ) :
    ∃ k : ℕ, 2^(N+k) < 4^k :=
  GPTConsolidatedParity.one_dimensional_growth_passes N

theorem two_dimensional_control (N : ℕ) :
    ¬ ∃ k : ℕ, 4^(N+k) < 4^k := by
  rintro ⟨k,hk⟩
  exact GPTConsolidatedParity.two_dimensional_growth_fails N k hk

theorem symmetry_order_control (n : ℕ) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s, L (2-s) = (-1:ℂ)^n * L s) ∧ analyticOrderAt L 1 = n := by
  refine ⟨fun s ↦ (s-1)^n, by fun_prop, ?_, analyticOrderAt_centeredMonomial⟩
  intro s
  change (2-s-1)^n = (-1:ℂ)^n*(s-1)^n
  rw [show 2-s-1 = (-1:ℂ)*(s-1) by ring, mul_pow]

theorem finite_sample_ambiguity (m r : ℕ) :
    ∃ F G : ℂ → ℂ, Differentiable ℂ F ∧ Differentiable ℂ G ∧
      (∀ j : ℕ, j < m → F ((j+2:ℕ):ℂ) = G ((j+2:ℕ):ℂ)) ∧
      analyticOrderAt F 1 = 0 ∧ analyticOrderAt G 1 = r := by
  let U : ℂ → ℂ := fun z ↦ ∏ j ∈ Finset.range m, (z - ((j+2:ℕ):ℂ))
  have hd : Differentiable ℂ U := by
    unfold U
    fun_prop
  have hn : U 1 ≠ 0 := by
    unfold U
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    intro h
    have hh : (1:ℕ) = j+2 := by exact_mod_cast h
    omega
  refine ⟨U, U * (fun z ↦ (z-1)^r), hd, hd.mul (by fun_prop), ?_,
    (hd.analyticAt 1).analyticOrderAt_eq_zero.mpr hn, ?_⟩
  · intro j hj
    have hz : U ((j+2:ℕ):ℂ) = 0 := by
      unfold U
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) (sub_self _)
    change U ((j+2:ℕ):ℂ) = U ((j+2:ℕ):ℂ) * (((j+2:ℕ):ℂ)-1)^r
    rw [hz,zero_mul]
  · rw [analyticOrderAt_mul (hd.analyticAt 1) (by fun_prop),
      (hd.analyticAt 1).analyticOrderAt_eq_zero.mpr hn,zero_add]
    exact analyticOrderAt_centeredMonomial

#print axioms finite_rank_control
#print axioms free_rank_control
#print axioms exact_stationary_control
#print axioms doubled_growth_negative_control
#print axioms quadrupled_growth_negative_control
#print axioms parity_alone_negative_control
#print axioms parity_growth_positive_control
#print axioms one_dimensional_control
#print axioms two_dimensional_control
#print axioms symmetry_order_control
#print axioms finite_sample_ambiguity
end GPTConsolidatedControls
