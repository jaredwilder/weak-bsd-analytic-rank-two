import Hecke7ActualUpperHalf
import Hecke7CMRelations
import GenuineCM31LevelTrace
import Mathlib
/-!
MAIN HEegner-EULER-SYSTEM HARD WALL: specialize the unconditional FULL
Hecke-7 analytic elliptic log identity to the ACTUAL 217152800-level
conductor Heegner discriminant -31 triple. TWO real class3 points are
exactly the b=0,3 horizontal correspondences; the five remaining
p=7 vertical CM points form the exact obstruction to the class trace.

This is the actual full 3-point CM logarithmic orbit equality; no
assumed Gross-Zagier, Kolyvagin, analytic rank, or numerical cutoff.
-/
namespace GPT6HardTrace
open Complex GPT6HardGZK
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable def vertical7LogTrace : ℂ :=
 ∑ b ∈ ((Finset.univ : Finset (ZMod 7)).erase 0).erase 3,
    qlog (FearlessSquarefreeAnalytic.W 2605)
      ((tau (0:Fin 3)+(b.val:ℝ):ℂ)/7)

/-- True full rank-three E2605 Heegner LOG trace over three exact
conductor-level CM classes. It differs from the principal CM log by
the 7-dilated log and the five explicit vertical level-7 CM terms.
The latter, NOT coefficient analysis, is the remaining genuine
arithmetic Heegner norm/height gate. -/
theorem actual_E2605_CM31_Hecke7_horizontal_vertical_trace :
  actual_CM31_heegner_E2605_logTrace =
   qlog (FearlessSquarefreeAnalytic.W 2605) (tau (0:Fin 3)) -
   qlog (FearlessSquarefreeAnalytic.W 2605) (7*tau (0:Fin 3)) -
   vertical7LogTrace := by
  let E := FearlessSquarefreeAnalytic.W 2605
  let f : ZMod 7→ℂ := fun b => qlog E
      ((tau (0:Fin 3)+(b.val:ℝ):ℂ)/7)
  have hsum0 : (∑ b:ZMod 7, f b) =
      (∑ b∈(Finset.univ : Finset (ZMod 7)).erase 0, f b) + f 0 :=
        (Finset.sum_erase_add Finset.univ f (Finset.mem_univ 0)).symm
  have h3mem : (3:ZMod 7) ∈ (Finset.univ : Finset (ZMod 7)).erase 0 := by
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    decide
  have hsum3 :
      (∑ b∈(Finset.univ : Finset (ZMod 7)).erase 0,f b) =
      (∑ b∈((Finset.univ : Finset (ZMod 7)).erase 0).erase 3,f b) + f 3 :=
    (Finset.sum_erase_add _ f h3mem).symm
  have hsum : (∑ b:ZMod 7, f b) =
       vertical7LogTrace + f 3 + f 0 := by
    rw [hsum0,hsum3]
    rfl
  have hHecke := actual_E2605_Hecke7_qlog_geometric
    (tau (0:Fin 3)) (true_CM31_tau_in_upper_half_plane 0)
  change (∑ b:ZMod 7,f b) + qlog E (7*tau (0:Fin 3)) = 0 at hHecke
  rw [hsum] at hHecke
  have hpair := actual_E2605_CM31_pair_are_seven_Hecke_neighbors
  change qlog E (tau (1:Fin 3))+qlog E (tau (2:Fin 3)) =
   qlog E ((tau (0:Fin 3)+0)/7) +
   qlog E ((tau (0:Fin 3)+3)/7) at hpair
  have hfh0 : f (0:ZMod 7) = qlog E (tau (0:Fin 3)/7) := by
    simp [f]
  have hfh3 : f (3:ZMod 7) = qlog E ((tau (0:Fin 3)+3)/7) := by
    have hv : (3:ZMod 7).val=3 := by decide
    change qlog E ((tau (0:Fin 3)+(((3:ZMod 7).val:ℝ):ℂ))/7) =
      qlog E ((tau (0:Fin 3)+3)/7)
    rw [hv]
    norm_num
  have hpair' : qlog E (tau (1:Fin 3))+qlog E (tau (2:Fin 3)) =
       f 0 + f 3 := by
    rw [hfh0,hfh3]
    simpa using hpair
  unfold actual_CM31_heegner_E2605_logTrace
  rw [Fin.sum_univ_three]
  change qlog E (tau (0:Fin 3)) + qlog E (tau (1:Fin 3)) +
    qlog E (tau (2:Fin 3)) = _
  change qlog E (tau (0:Fin 3)) + qlog E (tau (1:Fin 3)) +
    qlog E (tau (2:Fin 3)) = qlog E (tau (0:Fin 3)) -
      qlog E (7*tau (0:Fin 3)) - vertical7LogTrace
  linear_combination hpair' + hHecke

#print axioms actual_E2605_CM31_Hecke7_horizontal_vertical_trace
end GPT6HardTrace
