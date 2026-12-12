import AbsoluteResidue
/-! Genuine prime-characteristic residue algebra and Frobenius on the
actual localization of the algebraic integers. -/
namespace BSDAbsolute
open NumberField
open scoped NumberField Pointwise Topology
set_option maxHeartbeats 1500000
variable {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L]

theorem residue_charP (P : Ideal (𝓞 L)) [P.IsPrime] (p : ℕ) [Fact p.Prime]
    (hu : P.under ℤ = Ideal.span {(p:ℤ)}) :
    CharP (𝓞 L ⧸ P) p := by
  let e : (ℤ ⧸ P.under ℤ) ≃+* ZMod p :=
    (Ideal.quotEquivOfEq hu).trans (Int.quotientSpanNatEquivZMod p)
  let f : ZMod p →+* (𝓞 L ⧸ P) :=
    (algebraMap (ℤ ⧸ P.under ℤ) (𝓞 L ⧸ P)).comp e.symm.toRingHom
  exact CharP.of_ringHom_of_ne_zero f p (Fact.out : p.Prime).ne_zero

theorem localized_frobenius (P : Ideal (𝓞 L)) [P.IsPrime] (p : ℕ)
    (hu : P.under ℤ = Ideal.span {(p:ℤ)})
    (g : L ≃ₐ[ℚ] L) (hg : IsArithFrobAt ℤ g P) (x : Localization.AtPrime P) :
    IsLocalRing.residue _ (hg.localize x) = (IsLocalRing.residue _ x)^p := by
  have hc : Nat.card (ℤ ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime P)).under ℤ) = p := by
    rw [← Ideal.under_under (B:=𝓞 L),Localization.AtPrime.under_maximalIdeal,hu,
      Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,Nat.card_zmod]
  have h := hg.isArithFrobAt_localize.mk_apply x
  rwa [hc] at h

#print axioms residue_charP
#print axioms localized_frobenius
end BSDAbsolute
