import FormalConjectures.Millennium.BSD
import Mathlib
/-! Arithmetic certificate for exact rank and several live reduction hypotheses. -/
namespace GPTConsolidated
open Filter
open scoped Topology

theorem finite_rank_zero (A : Type) [AddCommGroup A] [Finite A] :
    Module.rank ℤ A = 0 := by
  rw [Module.rank_eq_zero_iff_isTorsion]
  intro x
  refine ⟨⟨(Nat.card A : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast (Nat.card_pos (α := A)).ne')⟩, ?_⟩
  change (Nat.card A : ℤ) • x = 0
  exact_mod_cast (card_nsmul_eq_zero' (x := x))

theorem finite_quotient_rank_span (A : Type) [AddCommGroup A] (S : Submodule ℤ A)
    [Finite (A ⧸ S)] : Module.rank ℤ A = Module.rank ℤ S := by
  rw [← S.rank_quotient_add_rank, finite_rank_zero (A ⧸ S), zero_add]

theorem finite_cyclic_quotient_rank (A : Type) [AddCommGroup A] (P : A)
    (h : Finite (A ⧸ Submodule.span ℤ ({P} : Set A))) : Module.rank ℤ A ≤ 1 := by
  letI : Finite (A ⧸ Submodule.span ℤ ({P} : Set A)) := h
  rw [finite_quotient_rank_span A (Submodule.span ℤ ({P} : Set A))]
  simpa using (rank_span_le (R := ℤ) ({P} : Set A))

theorem nontorsion_of_finrank_ne_zero (A : Type) [AddCommGroup A]
    (h : Module.finrank ℤ A ≠ 0) : ∃ a : A, ∀ n : ℕ, n ≠ 0 → n • a ≠ 0 := by
  by_contra! hno
  apply h
  apply Module.IsTorsion.finrank_eq_zero
  intro x
  obtain ⟨n, hn, hx⟩ := hno x
  refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hn)⟩, ?_⟩
  change (n : ℤ) • x = 0
  exact_mod_cast hx

theorem no_large_prime_torsion (A : Type) [AddCommGroup A] [Finite A] :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → ∀ x : A, p • x = 0 → x = 0 := by
  refine ⟨Nat.card A, fun p hp hb x hx ↦ ?_⟩
  have hd : addOrderOf x ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
  rcases (Nat.dvd_prime hp).mp hd with h1 | h2
  · have := addOrderOf_nsmul_eq_zero x
    simpa [h1] using this
  · have hc := Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard x)
    omega

theorem local_reflection (Λ B : ℂ → ℂ) (ε : ℂ)
    (hr : ∀ z, Λ (2-z) = ε * Λ z) (hb : ∀ z : ℂ, 0 < z.re → Λ z = B z) :
    (fun z ↦ B (2-z)) =ᶠ[𝓝 1] fun z ↦ ε * B z := by
  have hl : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hu : ∀ᶠ z : ℂ in 𝓝 1, z.re < 2 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by norm_num)
  filter_upwards [hl, hu] with z h1 h2
  have h3 : 0 < (2-z).re := by simp; linarith
  rw [← hb _ h1, ← hb _ h3, hr]

#print axioms finite_rank_zero
#print axioms finite_quotient_rank_span
#print axioms finite_cyclic_quotient_rank
#print axioms nontorsion_of_finrank_ne_zero
#print axioms no_large_prime_torsion
#print axioms local_reflection
end GPTConsolidated
