import FormalConjectures.Millennium.BSD
import Mathlib
/-! Rank certificate using a finite quotient and exponential growth comparisons. -/
namespace GPTConsolidated
open Complex

theorem finite_index_basis_rank (A : Type) [AddCommGroup A] (r : ℕ)
    (v : Fin r → A) (hv : LinearIndependent ℤ v)
    (hf : Finite (A ⧸ Submodule.span ℤ (Set.range v))) :
    Module.finrank ℤ A = r := by
  let S := Submodule.span ℤ (Set.range v)
  haveI : Finite (A ⧸ S) := hf
  have hz : Module.rank ℤ (A ⧸ S) = 0 := by
    rw [Module.rank_eq_zero_iff_isTorsion]
    intro x
    refine ⟨⟨(Nat.card (A ⧸ S) : ℤ),
      mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast (Nat.card_pos (α := A ⧸ S)).ne')⟩, ?_⟩
    change (Nat.card (A ⧸ S) : ℤ) • x = 0
    exact_mod_cast (card_nsmul_eq_zero' (x := x))
  have hr : Module.rank ℤ S = r := by
    dsimp [S]
    rw [rank_span hv]
    simpa using (Cardinal.mk_range_eq_of_injective hv.injective)
  have hr' : Module.rank ℤ A = r := by
    rw [← S.rank_quotient_add_rank, hz, zero_add, hr]
  exact Module.finrank_eq_of_rank_eq hr'

theorem finite_index_taylor_certificate
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasAnalyticContinuation E L)
    (r : ℕ) (v : Fin r → E.Point)
    (hv : LinearIndependent ℤ v)
    (hf : Finite (E.Point ⧸ Submodule.span ℤ (Set.range v)))
    (ha : analyticOrderAt L 1 = r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨L, hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, ha,
    finite_index_basis_rank E.Point r v hv hf]
  rfl

theorem exponent_le_of_eventual_domination {r a C N : ℕ}
    (h : ∀ n ≥ N, 2^(r*n) ≤ C*2^(a*n)) : r ≤ a := by
  by_contra hn
  have hlt : a+1 ≤ r := by omega
  let n := max N C
  have h1 : 2^(a*n+n) ≤ 2^(r*n) := by
    apply Nat.pow_le_pow_right (by decide)
    simpa [Nat.add_mul] using Nat.mul_le_mul_right n hlt
  rw [pow_add] at h1
  have h2 := h n (le_max_left _ _)
  have hh : 2^n ≤ C := by
    simpa [Nat.mul_comm] using h1.trans h2
  have hc : C ≤ n := le_max_right _ _
  have hn' : n < 2^n := Nat.lt_pow_self (by decide)
  omega

theorem exponent_eq_of_comparable_growth {r a C D N : ℕ}
    (h1 : ∀ n ≥ N, 2^(r*n) ≤ C*2^(a*n))
    (h2 : ∀ n ≥ N, 2^(a*n) ≤ D*2^(r*n)) : r = a :=
  le_antisymm (exponent_le_of_eventual_domination h1)
    (exponent_le_of_eventual_domination h2)

theorem no_parity_only_upper_bound (r : ℕ) :
    ∃ a : ℕ, r % 2 = a % 2 ∧ r+1 < a := by
  exact ⟨r+2, by omega, by omega⟩

#print axioms finite_index_basis_rank
#print axioms finite_index_taylor_certificate
#print axioms exponent_le_of_eventual_domination
#print axioms exponent_eq_of_comparable_growth
#print axioms no_parity_only_upper_bound
end GPTConsolidated
