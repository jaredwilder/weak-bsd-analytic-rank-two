import IdealZetaCoeff
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain Asymptotics
open scoped Topology nonZeroDivisors
noncomputable section
set_option maxHeartbeats 600000
variable (K:Type*) [Field K] [NumberField K]
theorem fiber_card (n:ℕ) (hn:n≠0) :
    Nat.card {I:J K // absNorm I.val=n}=Nat.card {I:Ideal (O K) // absNorm I=n} := by
  let e : {I:J K // absNorm I.val=n} ≃ {I:Ideal (O K) // absNorm I=n} :=
    { toFun := fun I => ⟨I.val.val,I.property⟩
      invFun := fun I => ⟨⟨I.val,fun h => hn (I.property.symm.trans (absNorm_eq_zero_iff.mpr h))⟩,I.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

theorem enn_fiber (s:ℝ) (n:ℕ) :
    (∑' I:{I:J K // absNorm I.val=n}, ENNReal.ofReal (iw K s I.val)) =
       ENNReal.ofReal (nw K s n) := by
  by_cases hn:n=0
  · subst n
    haveI : IsEmpty {I:J K // absNorm I.val=0} := ⟨fun I => I.val.property (absNorm_eq_zero_iff.mp I.property)⟩
    simp [nw]
  · haveI : Finite {I:Ideal (O K) // absNorm I=n} := finite_setOfPred_absNorm_eq n
    haveI : Finite {I:J K // absNorm I.val=n} :=
      Finite.of_injective (fun I : {I:J K // absNorm I.val=n} => (⟨I.val.val,I.property⟩ : {I:Ideal (O K) // absNorm I=n})) (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : {I:Ideal (O K) // absNorm I=n} => z.val) h)))
    letI := Fintype.ofFinite {I:J K // absNorm I.val=n}
    have he (I:{I:J K // absNorm I.val=n}) : iw K s I.val=(n:ℝ)^(-s) := by simp [iw,I.property]
    rw [tsum_fintype]
    simp only [he,Finset.sum_const,Finset.card_univ]
    rw [←Nat.card_eq_fintype_card,fiber_card K n hn,nsmul_eq_mul,nw,if_neg hn,coeff,
        ENNReal.ofReal_mul (by positivity)]
    simp
theorem enn_total (s:ℝ) :
    (∑' I:J K,ENNReal.ofReal (iw K s I)) = ∑' n:ℕ,ENNReal.ofReal (nw K s n) := by
  rw [←ENNReal.tsum_fiberwise (fun I:J K => ENNReal.ofReal (iw K s I)) (fun I => absNorm I.val)]
  apply tsum_congr
  intro n
  exact enn_fiber K s n

theorem nw_nonneg (s:ℝ) (n:ℕ) : 0≤nw K s n := by
  unfold nw coeff; split_ifs <;> positivity
end
#print axioms enn_total
end GPT62Cyclic
