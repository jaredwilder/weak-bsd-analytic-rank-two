import IdealZetaFiber
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain Asymptotics
open scoped Topology nonZeroDivisors
noncomputable section
set_option maxHeartbeats 600000
variable (K:Type*) [Field K] [NumberField K]
theorem iw_summable {s:ℝ} (hs:1<s) : Summable (iw K s) := by
  have hh : (∑' I:J K,ENNReal.ofReal (iw K s I))≠⊤ := by
    rw [enn_total,←ENNReal.ofReal_tsum_of_nonneg (nw_nonneg K s) (nw_summable K hs)]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.summable_toReal hh).congr (fun I => ENNReal.toReal_ofReal (iw_nonneg K s I))

end
#print axioms iw_summable
end GPT62Cyclic
