import GaloisNineEquiv
/-! Precisely identify the first-coordinate zero and second-coordinate
nonzero Galois line in an actual finite degree-nine extension. -/
namespace CrossCloseNine
open NumberField
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

def firstCharacter : Pair3 →* Multiplicative (ZMod 3) where
  toFun x := Multiplicative.ofAdd (Multiplicative.toAdd x).1
  map_one' := rfl
  map_mul' _ _ := rfl

def secondCharacter : Pair3 →* Multiplicative (ZMod 3) where
  toFun x := Multiplicative.ofAdd (Multiplicative.toAdd x).2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem firstCharacter_surjective : Function.Surjective firstCharacter := by
  intro x
  let y : Pair3 := Multiplicative.ofAdd (Multiplicative.toAdd x, (0:ZMod 3))
  exact ⟨y,rfl⟩

theorem characters_determine (x:Pair3)
    (h1:firstCharacter x=1) (h2:secondCharacter x=1) : x=1 := by
  apply (Multiplicative.toAdd).injective
  change Multiplicative.toAdd x = ((0:ZMod 3), (0:ZMod 3))
  apply Prod.ext
  · exact congrArg Multiplicative.toAdd h1
  · exact congrArg Multiplicative.toAdd h2

variable {K L : Type*} [Field K] [NumberField K]
  [Field L] [Algebra K L] [IsGalois K L]

def firstNineCharacter (h:(L≃ₐ[K]L)→*Pair3)
    (hc:Continuous (h:(L≃ₐ[K]L)→Pair3)) (hs:Function.Surjective h) :
    (quotientField h ≃ₐ[K] quotientField h) →* Multiplicative (ZMod 3) :=
  firstCharacter.comp (galNineEquiv h hc hs).toMonoidHom

def firstNineLine (h:(L≃ₐ[K]L)→*Pair3)
    (hc:Continuous (h:(L≃ₐ[K]L)→Pair3)) (hs:Function.Surjective h) :
    Subgroup (quotientField h ≃ₐ[K] quotientField h) :=
  (firstNineCharacter h hc hs).ker

theorem firstNineLine_normal (h:(L≃ₐ[K]L)→*Pair3)
    (hc:Continuous (h:(L≃ₐ[K]L)→Pair3)) (hs:Function.Surjective h) :
    (firstNineLine h hc hs).Normal :=
  MonoidHom.normal_ker _

theorem firstNineLine_card (h:(L≃ₐ[K]L)→*Pair3)
    (hc:Continuous (h:(L≃ₐ[K]L)→Pair3)) (hs:Function.Surjective h) :
    Nat.card (firstNineLine h hc hs)=3 := by
  letI : FiniteDimensional K (quotientField h) := quotientField_finite h hc
  letI : IsGalois K (quotientField h) := quotientField_galois h
  have hsurj : Function.Surjective (firstNineCharacter h hc hs) :=
    firstCharacter_surjective.comp (galNineEquiv h hc hs).surjective
  have hi : (firstNineLine h hc hs).index=3 := by
    change (firstNineCharacter h hc hs).ker.index=3
    rw [Subgroup.index_ker,(MonoidHom.range_eq_top).mpr hsurj]
    calc
      Nat.card (↥(⊤ : Subgroup (Multiplicative (ZMod 3)))) =
        Nat.card (Multiplicative (ZMod 3)) :=
          Nat.card_congr ((Subgroup.topEquiv):
             (↥(⊤:Subgroup (Multiplicative (ZMod 3)))) ≃*
                Multiplicative (ZMod 3))
      _=3 := by change Nat.card (ZMod 3)=3; exact Nat.card_zmod 3
  have h9 : Nat.card (quotientField h ≃ₐ[K] quotientField h)=9 :=
    (IsGalois.card_aut_eq_finrank K (quotientField h)).trans
      (quotientField_degree_nine h hc hs)
  have he := (firstNineLine h hc hs).index_mul_card
  rw [hi,h9] at he
  omega

theorem firstNineLine_detects_second
    (h:(L≃ₐ[K]L)→*Pair3)
    (hc:Continuous (h:(L≃ₐ[K]L)→Pair3)) (hs:Function.Surjective h)
    (g:quotientField h ≃ₐ[K] quotientField h)
    (hg:g∈firstNineLine h hc hs) (ho:orderOf g=3) :
    firstCharacter (galNineEquiv h hc hs g)=1 ∧
      secondCharacter (galNineEquiv h hc hs g)≠1 := by
  have hfirst : firstCharacter (galNineEquiv h hc hs g)=1 :=
    MonoidHom.mem_ker.mp hg
  refine ⟨hfirst,?_⟩
  intro hsecond
  have he : galNineEquiv h hc hs g=1 :=
    characters_determine _ hfirst hsecond
  have hg1 : g=1 := (galNineEquiv h hc hs).injective
    (he.trans (map_one (galNineEquiv h hc hs).toMonoidHom).symm)
  rw [hg1,orderOf_one] at ho
  norm_num at ho

#print axioms firstCharacter_surjective
#print axioms characters_determine
#print axioms firstNineLine_normal
#print axioms firstNineLine_card
#print axioms firstNineLine_detects_second
end
end CrossCloseNine
