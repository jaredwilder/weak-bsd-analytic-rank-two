import CubicArithmeticFrobenius
/-! Detect a prescribed faithful C3 Galois character at infinitely many
genuine arithmetic Frobenius elements. Nonzero scalar follows, not assumed.
No general Chebotarev. -/
namespace CrossCloseCubic
open NumberField Ideal Filter Set IsDedekindDomain GPT62Cyclic BSDDegreeOne
noncomputable section
set_option maxHeartbeats 1500000

theorem hom_injective_of_prime_card_nontrivial
    {G H : Type*} [Group G] [Group H]
    (hcard : Nat.card G = 3) (f:G→*H)
    (h : ∃ g:G, f g ≠ 1) :
    Function.Injective f := by
  letI : Fact (Nat.Prime (Nat.card G)) := ⟨by rw [hcard]; decide⟩
  rcases f.ker.eq_bot_or_eq_top_of_prime_card with hk|hk
  · exact (MonoidHom.ker_eq_bot_iff f).mp hk
  · obtain ⟨g,hg⟩:=h
    apply False.elim
    apply hg
    exact MonoidHom.mem_ker.mp (hk.symm ▸ Subgroup.mem_top g)

theorem nonzero_at_order_three
    {G H : Type*} [Group G] [Group H]
    (hcard : Nat.card G = 3) (f:G→*H)
    (hf : ∃ g:G, f g ≠ 1) (g:G) (hg:orderOf g=3) :
    f g ≠ 1 := by
  intro hz
  have he : g=1 := (hom_injective_of_prime_card_nontrivial hcard f hf)
    (hz.trans (map_one f).symm)
  rw [he,orderOf_one] at hg
  norm_num at hg

variable (K L : Type*) [Field K] [NumberField K]
  [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L]
variable (N:Type*) [Field N] [NumberField N]
  [Algebra L N] [FiniteDimensional L N] [IsGalois L N]

theorem infinitely_cubic_detected_scalar
    (hL:Module.finrank K L=3) (hN:Module.finrank L N=3)
    (χ:(N≃ₐ[L]N)→*Multiplicative (ZMod 3))
    (hχ : ∃ g:N≃ₐ[L]N, χ g ≠ 1) :
    ¬ ({q:P L | q∈selectedCubicLinePrime K L N ∧
        ∃ (Q:P N) (g:N≃ₐ[L]N),
          Q.asIdeal.under (O L)=q.asIdeal ∧
          IsArithFrobAt (O L) g Q.asIdeal ∧
          χ g ≠ 1}).Finite := by
  intro hf
  apply infinitely_selected_cubic_frobenius K L N hL hN
  apply hf.subset
  intro q hq
  obtain ⟨Q,g,hQg,hfrob,hord⟩:=hq.2
  have hcard : Nat.card (N≃ₐ[L]N)=3 :=
    (IsGalois.card_aut_eq_finrank L N).trans hN
  exact ⟨hq.1,Q,g,hQg,hfrob,
    nonzero_at_order_three hcard χ hχ g hord⟩

#print axioms hom_injective_of_prime_card_nontrivial
#print axioms nonzero_at_order_three
#print axioms infinitely_cubic_detected_scalar
end
end CrossCloseCubic
