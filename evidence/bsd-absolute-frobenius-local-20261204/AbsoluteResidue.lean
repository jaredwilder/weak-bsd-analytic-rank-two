import AbsolutePrime
/-! The genuine residue field of a prime of the full algebraic closure,
not an abstract chosen finite-field closure. -/
namespace BSDAbsolute
open NumberField Polynomial
open scoped NumberField Pointwise Topology
set_option maxHeartbeats 1500000
variable {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L] [IsAlgClosed L]

theorem residue_maximal (P : Ideal (𝓞 L)) [P.IsPrime] (hp : P.under ℤ ≠ ⊥) :
    P.IsMaximal := by
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R:=ℤ) P
  exact Ring.DimensionLEOne.maximalOfPrime hp (Ideal.IsPrime.under ℤ P)

theorem integer_monic_root (q : (𝓞 L)[X]) (hm : q.Monic) (hd : q.degree ≠ 0) :
    ∃ x : 𝓞 L, q.eval x = 0 := by
  let f := algebraMap (𝓞 L) L
  have hd' : (q.map f).degree ≠ 0 := by
    rwa [degree_map_eq_of_injective RingOfIntegers.coe_injective]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (q.map f) hd'
  have hi : IsIntegral (𝓞 L) x := ⟨q,hm,by
    change q.eval₂ f x = 0
    rw [eval₂_eq_eval_map]
    exact hx⟩
  have hi' : IsIntegral ℤ x := isIntegral_trans x hi
  let y : 𝓞 L := ⟨x,hi'⟩
  refine ⟨y,RingOfIntegers.ext ?_⟩
  change f (q.eval y) = f 0
  rw [← eval_map_apply, map_zero]
  exact hx

theorem residue_algClosed (P : Ideal (𝓞 L)) [P.IsMaximal] :
    letI := Ideal.Quotient.field P
    IsAlgClosed (𝓞 L ⧸ P) := by
  letI := Ideal.Quotient.field P
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  let f := Ideal.Quotient.mk P
  obtain ⟨q,hq,hd,hmonic⟩ := lifts_and_degree_eq_and_monic
    (mem_lifts_of_surjective (f:=f) Ideal.Quotient.mk_surjective p) hm
  have hdeg : q.degree ≠ 0 := by
    rw [hd]
    exact (degree_pos_of_irreducible hi).ne'
  obtain ⟨x,hx⟩ := integer_monic_root q hmonic hdeg
  refine ⟨f x,?_⟩
  rw [← hq, eval_map_apply,hx,map_zero]

theorem residue_frob_power (P : Ideal (𝓞 L)) (p : ℕ)
    (hu : P.under ℤ = Ideal.span {(p:ℤ)})
    (g : L ≃ₐ[ℚ] L) (hg : IsArithFrobAt ℤ g P) (x : 𝓞 L) :
    Ideal.Quotient.mk P (g • x) = (Ideal.Quotient.mk P x)^p := by
  have hc : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [hu,Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,Nat.card_zmod]
  have h := hg.mk_apply x
  change Ideal.Quotient.mk P (g • x) = (Ideal.Quotient.mk P x)^Nat.card (ℤ ⧸ P.under ℤ) at h
  rwa [hc] at h

theorem residue_frob_square (P : Ideal (𝓞 L)) (p : ℕ)
    (hu : P.under ℤ = Ideal.span {(p:ℤ)})
    (g : L ≃ₐ[ℚ] L) (hg : IsArithFrobAt ℤ g P) (x : 𝓞 L) :
    Ideal.Quotient.mk P (g^2 • x) = (Ideal.Quotient.mk P x)^(p^2) := by
  rw [pow_two,mul_smul,residue_frob_power P p hu g hg,residue_frob_power P p hu g hg,← pow_mul]
  rw [pow_two]

#print axioms residue_maximal
#print axioms integer_monic_root
#print axioms residue_algClosed
#print axioms residue_frob_power
#print axioms residue_frob_square
end BSDAbsolute
