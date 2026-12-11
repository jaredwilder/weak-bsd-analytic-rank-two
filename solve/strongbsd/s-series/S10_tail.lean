
namespace WeierstrassCurve.Affine

open HasseWeil

attribute [local instance] mordell_weil_Q

theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  obtain ⟨L, hA⟩ := exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ)
  have hM : HasMeromorphicContinuation E L := hA.hasMeromorphicContinuation
  have hweak : NumberField.WeakBSD E :=
    weakBSD_rank_one_of_descent E ⟨L, hM, hA.1 1, ?ord⟩ ?pos ?T2 ?card ?tors ?desc
  obtain ⟨L', hM', hord'⟩ := hweak
  have hLL : meromorphicOrderAt L 1 = meromorphicOrderAt L' 1 := by
    exact meromorphicOrderAt_congr (HasMeromorphicContinuation.unique hM hM' 1)
  refine ⟨L, hM, hLL.trans hord', ?sha, ?coeff⟩
  case sha =>
    -- Sha is finite: (a) one exponent n kills every class (bounded exponent),
    -- (b) the n-torsion Sha[n] is finite (it injects into the finite n-Selmer group),
    -- hence Sha = Sha[n] is finite.
    have hexp : ∃ n : ℕ, n ≠ 0 ∧ ∀ x : E.tateShafarevich, n • x = 0 := by
      refine ⟨2, two_ne_zero, fun x => ?_⟩
      apply Subtype.ext
      simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
      exact nsmul_eq_zero_of_mem_torsion x.2
    obtain ⟨n, hn, hkill⟩ := hexp
    have hsel : Finite {x : E.tateShafarevich // n • x = 0} := by
      exact Finite.of_injective (fun x => (x.1 : continuousCohomology 1 E.galoisRepresentation))
        (fun a b h => Subtype.ext (Subtype.ext h))
    have hall : ∀ x : E.tateShafarevich, x ∈ {x : E.tateShafarevich | n • x = 0} := hkill
    exact Finite.of_surjective (fun y : {x : E.tateShafarevich // n • x = 0} => y.1)
      (fun x => ⟨⟨x, hkill x⟩, rfl⟩)
  case coeff =>
    unfold NumberField.bsdQuotient
    rw [meromorphicTrailingCoeffAt]
    simp

end WeierstrassCurve.Affine

#print axioms WeierstrassCurve.Affine.fullBSD_Q
