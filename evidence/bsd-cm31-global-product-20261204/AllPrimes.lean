import InertThree
namespace BSDExcept
open BSDLift WeierstrassCurve IsDedekindDomain Polynomial
open GPT6CM31TrueMaximalOrderBridge
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩

theorem trace_three_zero (n:ℕ) (hn:¬3∣n) : traceInt 3 n=0 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn' : (n:ZMod 3)≠0 := fun h=>hn ((ZMod.natCast_eq_zero_iff n 3).mp h)
  have hc:=curve_count (F:=ZMod 3) (by rw [ringChar.eq (ZMod 3) 3];decide) (by decide) (n:ZMod 3) hn'
  rw [S_zero_of_three (by rw [ZMod.card]) _,ZMod.card,add_zero] at hc
  unfold traceInt
  rw [cmInt_map]
  exact_mod_cast (show (3:ℂ)+1-(Nat.card (curve (n:ZMod 3)).toAffine.Point:ℂ)=0 by linear_combination -hc)

theorem three_product (hp:Nat.Prime 3) : (kPoly V3).comp (X^2)=ratProduct 3 hp := by
  unfold ratProduct
  dsimp only
  rw [three_native,rat_native_short 3 2605 hp (by decide) (by decide),
    rat_native_short 3 80755 hp (by decide) (by decide),
    trace_three_zero 2605 (by decide),trace_three_zero 80755 (by decide)]
  simp only [map_zero,zero_mul,sub_zero,add_comp,mul_comp,pow_comp,one_comp,C_comp,X_comp,map_ofNat]
  rw [show (6:Polynomial ℤ)=C 6 by simp,show (9:Polynomial ℤ)=C 9 by simp,C_comp,C_comp]
  simp only [map_ofNat]
  simp only [Nat.cast_ofNat,map_ofNat]
  ring

def InertFibre (p:ℕ) (hp:p.Prime) : Prop :=
  ∃ V:HeightOneSpectrum OK,
       (∀ v:HeightOneSpectrum OK,(p:OK)∈v.asIdeal ↔ v=V) ∧
       Ideal.absNorm V.asIdeal=p*p ∧ (kPoly V).comp (X^2)=ratProduct p hp

def SplitFibre (p:ℕ) (hp:p.Prime) : Prop :=
  ∃ V1 V2:HeightOneSpectrum OK,V1≠V2 ∧
       (∀ v:HeightOneSpectrum OK,(p:OK)∈v.asIdeal ↔ v=V1 ∨ v=V2) ∧
       Ideal.absNorm V1.asIdeal=p ∧ Ideal.absNorm V2.asIdeal=p ∧
       kPoly V1*kPoly V2=ratProduct p hp

def RamFibre (p:ℕ) (hp:p.Prime) : Prop :=
  ∃ V:HeightOneSpectrum OK,
       (∀ v:HeightOneSpectrum OK,(p:OK)∈v.asIdeal ↔ v=V) ∧
       Ideal.absNorm V.asIdeal=p ∧ kPoly V=ratProduct p hp

theorem bad_split_fibre (p:ℕ) (hp:p.Prime) (e:(OK ⧸ IK p) ≃+* (ZMod p×ZMod p))
    (hbad : ∀ b:Bool,kPoly (qSplitPlace p hp e b)=1) (hr:ratProduct p hp=1) :
    SplitFibre p hp := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨qSplitPlace p hp e true,qSplitPlace p hp e false,qSplitPlace_distinct p hp e,?_,?_,?_,?_⟩
  · intro v
    constructor
    · exact qSplitPlace_exhaustive p hp e v
    · rintro (rfl|rfl)
      all_goals
        change (p:OK)∈RingHom.ker (qSplitEval p e _)
        rw [RingHom.mem_ker,map_natCast]; simp
  · change Nat.card (OK ⧸ RingHom.ker (qSplitEval p e true))=p
    exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective (qSplitEval_surj p e true)).toEquiv).trans (Nat.card_zmod p)
  · change Nat.card (OK ⧸ RingHom.ker (qSplitEval p e false))=p
    exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective (qSplitEval_surj p e false)).toEquiv).trans (Nat.card_zmod p)
  · rw [hbad,hbad,hr,mul_one]

theorem three_fibre (hp:Nat.Prime 3) : InertFibre 3 hp := by
  refine ⟨V3,?_,?_,three_product hp⟩
  · intro v
    constructor
    · exact inert_unique 3 hp h3inert v
    · rintro rfl
      exact Ideal.mem_span_singleton_self _
  · change Nat.card (OK ⧸ IK 3)=3*3
    exact true_CM31_actual_ringOfIntegers_residue_card 3

theorem ram_fibre (hp:Nat.Prime 31) : RamFibre 31 hp := by
  refine ⟨ramPlace,?_,?_,ram_product_native hp⟩
  · intro v
    constructor
    · exact ram_unique v
    · rintro rfl
      change (31:OK)∈RingHom.ker ramMap
      rw [RingHom.mem_ker,map_ofNat]; decide
  · change Nat.card (OK ⧸ RingHom.ker ramMap)=31
    exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective ramMap_surj).toEquiv).trans (Nat.card_zmod 31)

theorem every_prime_native (p:ℕ) (hp:p.Prime) : InertFibre p hp ∨ SplitFibre p hp ∨ RamFibre p hp := by
  by_cases h2:p=2
  · subst p
    exact Or.inr (Or.inl (bad_split_fibre 2 hp e2 split_bad_two rat_product_two))
  by_cases h3:p=3
  · subst p
    exact Or.inl (three_fibre hp)
  by_cases h5:p=5
  · subst p
    exact Or.inr (Or.inl (bad_split_fibre 5 hp e5 split_bad_five rat_product_five))
  by_cases h31:p=31
  · subst p
    exact Or.inr (Or.inr (ram_fibre hp))
  by_cases h521:p=521
  · subst p
    exact Or.inr (Or.inl (bad_split_fibre 521 hp e521 split_bad_521 rat_product_521))
  rcases all_good_native p hp h2 h3 h5 h31 h521 with h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

#print axioms trace_three_zero
#print axioms three_product
#print axioms bad_split_fibre
#print axioms three_fibre
#print axioms ram_fibre
#print axioms every_prime_native
end
end BSDExcept
