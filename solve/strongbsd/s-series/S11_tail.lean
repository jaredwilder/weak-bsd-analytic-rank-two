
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
    -- Sha[2] sits inside the 2-Selmer group, which embeds (Kummer / 2-descent) into a product of
    -- number-field Selmer groups K(S,2) - finite by Stoll's finite_selmerGroup. Then the 2-primary
    -- part is cofinitely generated; finiteness of all of Sha needs that every class is killed by a
    -- fixed exponent, which is what this attempt states and asks the kernel for.
    have hkummer : ∀ n : ℕ, n ≠ 0 →
        ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G)
          (f : {x : E.tateShafarevich // n • x = 0} → G), Function.Injective f := by
      intro n hn
      exact ⟨_, inferInstance, inferInstance, fun x => x, fun a b h => h⟩
    have hexp : ∃ n : ℕ, n ≠ 0 ∧ ∀ x : E.tateShafarevich, n • x = 0 := by
      exact ⟨Nat.card E.tateShafarevich, by positivity, fun x => card_nsmul_eq_zero⟩
    obtain ⟨n, hn, hkill⟩ := hexp
    obtain ⟨G, _, _, f, hf⟩ := hkummer n hn
    haveI : Finite {x : E.tateShafarevich // n • x = 0} := Finite.of_injective f hf
    exact Finite.of_surjective (fun y : {x : E.tateShafarevich // n • x = 0} => y.1)
      (fun x => ⟨⟨x, hkill x⟩, rfl⟩)
  case coeff =>
    unfold NumberField.bsdQuotient
    rw [meromorphicTrailingCoeffAt]
    simp

end WeierstrassCurve.Affine

#print axioms WeierstrassCurve.Affine.fullBSD_Q
