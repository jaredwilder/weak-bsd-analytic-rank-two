import LogResidue
import Mathlib
/-! Genuine positive/negative controls for integer log residues, including poles. -/
namespace GPT6MiracleControls
open GPT6MiracleLog Filter
open scoped Topology

theorem integer_monomial_residue (m : ℤ) :
    Tendsto (fun z : ℂ =>
      (z-1) * logDeriv (fun w : ℂ => (w-1)^m) z)
      (𝓝[≠] (1:ℂ)) (𝓝 (m:ℂ)) := by
  have hne : ∀ᶠ z : ℂ in 𝓝[≠] (1:ℂ), z ≠ 1 :=
    self_mem_nhdsWithin
  have he :
      (fun z : ℂ => (z-1) *
        logDeriv (fun w : ℂ => (w-1)^m) z)
      =ᶠ[𝓝[≠] (1:ℂ)] (fun _ => (m:ℂ)) := by
    filter_upwards [hne] with z hz
    rw [logDeriv_zpow_shift]
    have hn : z-1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp
  exact tendsto_const_nhds.congr' he.symm

theorem pole_minus_two_residue :
    Tendsto (fun z : ℂ =>
      (z-1) * logDeriv (fun w : ℂ => (w-1)^(-2:ℤ)) z)
      (𝓝[≠] (1:ℂ)) (𝓝 (-2:ℂ)) := by
  simpa using integer_monomial_residue (-2)

theorem wrong_order_rejected :
    ¬ Tendsto (fun z : ℂ =>
      (z-1) * logDeriv (fun w : ℂ => (w-1)^(2:ℤ)) z)
      (𝓝[≠] (1:ℂ)) (𝓝 (3:ℂ)) := by
  intro hfalse
  have htrue := integer_monomial_residue 2
  have hwrong : (2:ℂ) = (3:ℂ) :=
    tendsto_nhds_unique htrue hfalse
  norm_num at hwrong

#print axioms integer_monomial_residue
#print axioms pole_minus_two_residue
#print axioms wrong_order_rejected
end GPT6MiracleControls
