import ActualE2605K71DegreeOnePrime
/-! Genuine arithmetic Frobenius scalar test at all selected primes,
now also with residual degree one over original K71. -/
namespace CrossClosePair
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull
open CrossCloseSah CrossCloseOdd GPT62Morning groupCohomology
open MorningKummerClose GPT62Cyclic NumberField
open CrossCloseNine CrossCloseCubic
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : FiniteDimensional K71 residualField71 := residualField71_finite
local instance : NumberField residualField71 := residualField71_numberField
local instance : IsGalois residualField71 L71 :=
  IsGalois.tower_top_intermediateField residualField71
local instance : FiniteDimensional residualField71 actualNineField :=
  quotientField_finite actualE2605Pair actualE2605Pair_cont
local instance : NumberField actualNineField :=
  NumberField.of_module_finite residualField71 actualNineField
local instance : IsGalois residualField71 actualNineField :=
  quotientField_galois actualE2605Pair
local instance : FiniteDimensional K71 actualNineField :=
  FiniteDimensional.trans K71 residualField71 actualNineField
local instance : actualNineLine.Normal :=
  firstNineLine_normal actualE2605Pair actualE2605Pair_cont actualE2605Pair_surj
local instance : IsScalarTower K71 residualField71 E := IsScalarTower.of_algebraMap_eq' rfl
local instance : IsScalarTower K71 E actualNineField := IsScalarTower.of_algebraMap_eq' rfl
local instance : FiniteDimensional K71 E :=
  FiniteDimensional.left K71 E actualNineField
local instance : NumberField E := NumberField.of_module_finite K71 E
local instance : FiniteDimensional E actualNineField :=
  FiniteDimensional.right K71 E actualNineField
local instance : IsGalois E actualNineField :=
  IsGalois.tower_top_intermediateField (IntermediateField.fixedField actualNineLine)

theorem true_K71_selected_residue_one_over_F0
    (q : P E)
    (hq:q.asIdeal.inertiaDeg (O K71)=1) :
    q.asIdeal.inertiaDeg (O residualField71)=1 := by
  let q0 : Ideal (O residualField71) := q.asIdeal.under (O residualField71)
  letI : q.asIdeal.IsPrime := q.isPrime
  letI : q.asIdeal.LiesOver q0 := ⟨rfl⟩
  have ht := Ideal.inertiaDeg_tower (R:=O K71) q0 q.asIdeal
  have hp := Ideal.inertiaDeg_pos q.asIdeal (O residualField71)
  have hd : q.asIdeal.inertiaDeg (O residualField71) ∣ 1 := by
    rw [←hq,ht]
    exact ⟨q0.inertiaDeg (O K71), by ring⟩
  exact Nat.dvd_one.mp hd

theorem actual_K71_degree_one_scalar_evaluations
    (q : P E) (hq:q∈goodCubicPrime K71 E actualNineField) :
    ∃ (Q:P actualNineField)
      (g : actualNineField≃ₐ[residualField71]actualNineField),
      Q.asIdeal.under (O E)=q.asIdeal ∧
      IsArithFrobAt (O residualField71) g Q.asIdeal ∧
      firstCharacter (galNineEquiv actualE2605Pair
        actualE2605Pair_cont actualE2605Pair_surj g)=1 ∧
      secondCharacter (galNineEquiv actualE2605Pair
        actualE2605Pair_cont actualE2605Pair_surj g)≠1 := by
  have hN : Module.finrank E actualNineField=3 :=
    actualE2605_cubic_step_degree
  have hi : q.asIdeal.inertiaDegIn (O actualNineField) =
      Module.finrank E actualNineField := hq.2.2.trans hN.symm
  obtain ⟨Q,gE,hQg,hfrob,hord⟩ :=
    GPT62Cyclic.frob_order_full E actualNineField q hi
  let g : actualNineField≃ₐ[residualField71]actualNineField :=
    AlgEquiv.restrictScalars residualField71 gE
  have hgmem : g∈actualNineLine :=
    normalThreeField_frobenius_mem residualField71 actualNineField actualNineLine gE
  have hord' : orderOf g=3 := by
    have hh := orderOf_injective (AlgEquiv.restrictScalarsHom residualField71)
      (AlgEquiv.restrictScalars_injective residualField71) gE
    simpa [g] using (hh.trans hord).trans hN
  have ⟨hf0,hf1⟩ := firstNineLine_detects_second
    actualE2605Pair actualE2605Pair_cont actualE2605Pair_surj
    g hgmem hord'
  have hfF0 : IsArithFrobAt (O residualField71) g Q.asIdeal := by
    apply arith_frob_tower_degree_one residualField71 E actualNineField Q gE hfrob
    rw [hQg]
    exact true_K71_selected_residue_one_over_F0 q hq.1
  exact ⟨Q,g,hQg,hfF0,hf0,hf1⟩

#print axioms true_K71_selected_residue_one_over_F0
#print axioms actual_K71_degree_one_scalar_evaluations
end
end CrossClosePair
