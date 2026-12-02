import AuxMillionClose
import BinnedCertificate
namespace CrossCloseLattice
theorem actual_E80755_analytic_rank_zero :
    ∃ Lfun:ℂ→ℂ,
      HasseWeil.HasAnalyticContinuation (FearlessSquarefreeAnalytic.W 80755).toAffine Lfun ∧
      meromorphicOrderAt Lfun 1=0 := by
  apply actual_aux80755_rankzero_of_binned
  rw [suffix_0]
  norm_num [smallS]
#print axioms actual_E80755_analytic_rank_zero
end CrossCloseLattice
