import GridPartitionProof
import Mathlib
/-!
SOLVE campaign: 617 original integer records are not merely monotone.
This ties the (i,i+1) numerical panel in the finite-grid BSD theorem
to exactly the endpoints Cell.a and Cell.b of witness row i.
Unlike numerical replay, this is a genuine all-indices Lean theorem.
-/
namespace GPT6WitnessBridge
open FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem rows_length : FearlessGridWitness.rows.length = 617 := by decide

private theorem rows_adjoin :
    FearlessGridWitness.rows.IsChain (fun a b => a.b = b.a) := by
  decide

private theorem gridInt_left (i : ℕ) (hi : i < 617) :
    gridInt i = (FearlessGridWitness.rows[i]).a := by
  have hiRows : i < FearlessGridWitness.rows.length := by
    rw [rows_length]; exact hi
  have hiRaw : i < gridRaw.length := by rw [gridRaw_length]; omega
  unfold gridInt
  rw [List.getD_eq_getElem _ _ hiRaw]
  have hiAppend : i < ((FearlessGridWitness.rows.map FearlessGridWitness.Cell.a) ++
      [FearlessGridWitness.rows.getLast!.b]).length := by
    simpa only [gridRaw] using hiRaw
  change ((FearlessGridWitness.rows.map FearlessGridWitness.Cell.a) ++
      [FearlessGridWitness.rows.getLast!.b])[i] = (FearlessGridWitness.rows[i]).a
  rw [List.getElem_append_left (by simpa only [List.length_map] using hiRows)]
  rw [List.getElem_map]

private theorem gridInt_right_inner (i : ℕ) (hi : i + 1 < 617) :
    gridInt (i+1) =
      (FearlessGridWitness.rows[i]'(by rw [rows_length]; omega)).b := by
  have hiRows : i + 1 < FearlessGridWitness.rows.length := by
    rw [rows_length]; exact hi
  have hiRows0 : i < FearlessGridWitness.rows.length := by omega
  have h : (FearlessGridWitness.rows[i]'hiRows0).b =
      (FearlessGridWitness.rows[i+1]'hiRows).a :=
    (List.isChain_iff_getElem.mp rows_adjoin) i hiRows
  rw [h]
  exact gridInt_left (i+1) hi

private theorem gridInt_right_last :
    gridInt 617 = (FearlessGridWitness.rows[616]).b := by
  decide

theorem gridInt_panels_exact (i : ℕ) (hi : i < 617) :
    gridInt i = (FearlessGridWitness.rows[i]).a ∧
    gridInt (i+1) =
      (FearlessGridWitness.rows[i]'(by rw [rows_length]; omega)).b := by
  constructor
  · exact gridInt_left i hi
  · by_cases h : i+1<617
    · exact gridInt_right_inner i h
    · have hlast : i=616 := by omega
      subst i
      exact gridInt_right_last

theorem gridNode_panels_exact (i : ℕ) (hi : i < 617) :
    gridNode i = ((FearlessGridWitness.rows[i]).a:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    gridNode (i+1) = ((FearlessGridWitness.rows[i]).b:ℝ)/(FearlessGridWitness.S:ℝ) := by
  obtain ⟨hl,hr⟩ := gridInt_panels_exact i hi
  exact ⟨congrArg (fun z : ℤ => (z:ℝ)/(FearlessGridWitness.S:ℝ)) hl,
    congrArg (fun z : ℤ => (z:ℝ)/(FearlessGridWitness.S:ℝ)) hr⟩

#print axioms gridInt_panels_exact
#print axioms gridNode_panels_exact
end GPT6WitnessBridge
