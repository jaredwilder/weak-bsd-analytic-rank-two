import WholeEquivalent
namespace Campaign2
open Complex Filter
open scoped Topology
noncomputable def dyadicRank (E : WeierstrassCurve.Affine ℚ) :=
  Nat.log 2 (GPTConsolidatedDirect.freeDescent E.Point 2)
theorem dyadicRank_eq (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    dyadicRank E = Module.finrank ℤ E.Point := by
  haveI := GPTConsolidatedDirect.finite_generation_all E
  unfold dyadicRank
  rw [GPTConsolidatedDirect.free_descent_card, Nat.log_pow (by decide)]
def ArithmeticResidueLaw : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (l : Filter ℂ), l.NeBot ∧ l ≤ 𝓝[≠] (1:ℂ) ∧
      HasseWeil.HasMeromorphicContinuation E L ∧
      ∀ᶠ z in l, |((z-1)*logDeriv L z).re - (dyadicRank E:ℝ)| ≤ 1/2
theorem whole_iff_arithmetic_residue :
    (type_of% @WeierstrassCurve.Affine.Rat.weakBSD) ↔ ArithmeticResidueLaw := by
  constructor
  · intro h E hE
    rw [dyadicRank_eq E]
    exact (weakBSD_iff_sparse_residue_band E).mp (h E)
  · intro h E hE
    apply (weakBSD_iff_sparse_residue_band E).mpr
    have hh := h E
    rw [dyadicRank_eq E] at hh
    exact hh
#print axioms dyadicRank_eq
#print axioms whole_iff_arithmetic_residue
end Campaign2
