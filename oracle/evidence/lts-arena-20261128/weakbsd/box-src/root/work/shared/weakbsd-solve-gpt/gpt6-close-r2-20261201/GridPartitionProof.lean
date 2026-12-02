import RowsCertificate
import Mathlib
/-!
SOLVE campaign: promote the exact 617 ORIGINAL arithmetic witness
to an actual monotone 618-node real interval partition, required
by E2605_BSD_of_finite_cells_only. This verifies interval indexing
and reaches 200000 with no unproved finite-list assumptions.
-/
namespace GPT6WitnessBridge
open FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def gridRaw : List ℤ :=
  (FearlessGridWitness.rows.map FearlessGridWitness.Cell.a) ++
    [FearlessGridWitness.rows.getLast!.b]

def gridInt (i : ℕ) : ℤ :=
  gridRaw.getD i (gridRaw.getD 617 0)

noncomputable def gridNode (i : ℕ) : ℝ :=
  (gridInt i:ℝ)/(FearlessGridWitness.S:ℝ)

theorem gridRaw_length : gridRaw.length = 618 := by decide
theorem gridRaw_pairwise : gridRaw.Pairwise (·≤·) := by
  rw [← List.isChain_iff_pairwise]
  decide
theorem gridRaw_start : gridInt 0 = FearlessGridWitness.S := by decide
theorem gridRaw_end : gridInt 617 ≥ FearlessGridWitness.S*200000 := by decide

private theorem index_le_of_pairwise
    {i j : ℕ} (hi : i < gridRaw.length) (hj : j < gridRaw.length)
    (hij : i ≤ j) :
    gridRaw[i] ≤ gridRaw[j] := by
  have hh := gridRaw_pairwise.rel_get_of_le
    (a:=⟨i,hi⟩) (b:=⟨j,hj⟩)
    (show (⟨i,hi⟩:Fin gridRaw.length) ≤ ⟨j,hj⟩ by exact hij)
  simpa only [List.get_eq_getElem] using hh

theorem gridInt_monotone : Monotone gridInt := by
  intro i j hij
  have h617 : 617 < gridRaw.length := by rw [gridRaw_length]; omega
  by_cases hi : i < gridRaw.length
  · by_cases hj : j < gridRaw.length
    · simp only [gridInt]
      rw [List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ hj]
      exact index_le_of_pairwise hi hj hij
    · have hJ : gridRaw.length ≤ j := Nat.le_of_not_gt hj
      simp only [gridInt]
      rw [List.getD_eq_getElem _ _ hi,
        List.getD_eq_default _ _ hJ,
        List.getD_eq_getElem _ _ h617]
      exact index_le_of_pairwise hi h617 (by rw [gridRaw_length] at hi; omega)
  · have hI : gridRaw.length ≤ i := Nat.le_of_not_gt hi
    have hJ : gridRaw.length ≤ j := hI.trans hij
    simp only [gridInt]
    rw [List.getD_eq_default _ _ hI,
      List.getD_eq_default _ _ hJ]

theorem gridNode_monotone : Monotone gridNode := by
  intro i j hij
  unfold gridNode
  have h := gridInt_monotone hij
  have h' : (gridInt i:ℝ) ≤ (gridInt j:ℝ) := by exact_mod_cast h
  exact div_le_div_of_nonneg_right h' (by norm_num [FearlessGridWitness.S])

theorem gridNode_start : gridNode 0 = 1 := by
  unfold gridNode
  rw [gridRaw_start]
  have h : (FearlessGridWitness.S:ℝ) ≠ 0 := by norm_num [FearlessGridWitness.S]
  exact div_self h

theorem gridNode_end : 200000 ≤ gridNode 617 := by
  unfold gridNode
  have h := gridRaw_end
  have hReal : (200000:ℝ)*(FearlessGridWitness.S:ℝ) ≤ (gridInt 617:ℝ) := by
    exact_mod_cast h
  have hs : (0:ℝ)<(FearlessGridWitness.S:ℝ) := by norm_num [FearlessGridWitness.S]
  apply (le_div_iff₀ hs).mpr
  simpa [mul_comm] using hReal

#print axioms gridRaw_pairwise
#print axioms gridInt_monotone
#print axioms gridNode_monotone
#print axioms gridNode_start
#print axioms gridNode_end
end GPT6WitnessBridge
