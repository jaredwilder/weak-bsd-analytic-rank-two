import HybridGrid25K
import SignedOriginalPanelCore
import GridBounds
import CellRealSound
import Mathlib
/-!
SOLVE: variable error INTEGER receipt to true REAL signed panel soundness.
The earlier verified row bridge was hard-wired to eps=1/10000.
This uniform theorem proves sign-correct soundness for ANY exact
integer epsilon E/S and all cells, without one real number oracle.
-/
namespace GPT6FastHarness
open FearlessGridWitness GPT6CloseGrid GPT6CloseRankThree
open FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def validWithError (v : FearlessGridWitness.Cell) (E : ℤ) : Prop :=
  v.a ≥ FearlessGridWitness.S ∧ v.b ≥ v.a ∧ v.l ≥ 0 ∧ v.u ≥ v.l ∧
  v.d * FearlessGridWitness.S ^ 2 ≤
    (v.b-v.a)*(v.p-v.n-E)*
       (if 0 ≤ v.p-v.n-E then v.l else v.u)

instance (v : FearlessGridWitness.Cell) (E : ℤ) :
    Decidable (validWithError v E) := by
  unfold validWithError
  infer_instance

private theorem scale3_any
    (s d delta m e w : ℝ) (hs : 0 < s)
    (h : d*s^2 ≤ delta*(m-e)*w) :
    d/s ≤ (delta/s)*(m/s-e/s)*(w/s) := by
  have hs3 : 0 < s^3 := pow_pos hs _
  have hi : d*s^2/s^3 ≤ (delta*(m-e)*w)/s^3 :=
    (div_le_div_iff_of_pos_right hs3).mpr h
  calc
    d/s = d*s^2/s^3 := by field_simp
    _ ≤ _ := hi
    _ = (delta/s)*(m/s-e/s)*(w/s) := by field_simp

theorem valid_cell_real_lower_any_error
    (v : FearlessGridWitness.Cell) (E : ℤ)
    (hv : validWithError v E) :
    ((v.d:ℝ)/(FearlessGridWitness.S:ℝ)) ≤
      (((v.b-v.a:ℤ):ℝ)/(FearlessGridWitness.S:ℝ)) *
      ((((v.p-v.n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ)) -
           (E:ℝ)/(FearlessGridWitness.S:ℝ)) *
      (if 0 ≤ (((v.p-v.n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ)) -
           (E:ℝ)/(FearlessGridWitness.S:ℝ)
       then (v.l:ℝ)/(FearlessGridWitness.S:ℝ)
       else (v.u:ℝ)/(FearlessGridWitness.S:ℝ)) := by
  let s : ℝ := (FearlessGridWitness.S:ℝ)
  have hs : 0 < s := by norm_num [s, FearlessGridWitness.S]
  have hI : v.d * FearlessGridWitness.S^2 ≤
        (v.b-v.a)*(v.p-v.n-E)*
          (if 0 ≤ v.p-v.n-E then v.l else v.u) := hv.2.2.2.2
  have hSub : (((v.p-v.n-E:ℤ):ℝ)) =
      s*((((v.p-v.n:ℤ):ℝ))/s - ((E:ℝ)/s)) := by
    simp only [s, Int.cast_sub]
    field_simp [show (FearlessGridWitness.S:ℝ) ≠ 0 from ne_of_gt hs]
  have hSign : (0 ≤ v.p-v.n-E) ↔
      0 ≤ (((v.p-v.n:ℤ):ℝ))/s - ((E:ℝ)/s) := by
    constructor
    · intro h
      have hh : (0:ℝ) ≤ ((v.p-v.n-E:ℤ):ℝ) := by exact_mod_cast h
      rw [hSub] at hh
      exact (mul_nonneg_iff_of_pos_left hs).mp hh
    · intro h
      have hh : (0:ℝ) ≤ ((v.p-v.n-E:ℤ):ℝ) := by
        rw [hSub]
        exact mul_nonneg hs.le h
      exact_mod_cast hh
  by_cases hcase : 0 ≤ v.p-v.n-E
  · have hInt : v.d * FearlessGridWitness.S^2 ≤
        (v.b-v.a)*(v.p-v.n-E)*v.l := by
      simpa only [if_pos hcase] using hI
    have hReal : (v.d:ℝ)*s^2 ≤
        (((v.b-v.a:ℤ):ℝ)) *
        ((((v.p-v.n:ℤ):ℝ))-(E:ℝ)) * (v.l:ℝ) := by
      have hh := (Int.cast_le (R:=ℝ)).mpr hInt
      simpa [s] using hh
    have hh := scale3_any s (v.d:ℝ) ((v.b-v.a:ℤ):ℝ)
        ((v.p-v.n:ℤ):ℝ) (E:ℝ) (v.l:ℝ) hs hReal
    rw [if_pos (hSign.mp hcase)]
    simpa [s] using hh
  · have hInt : v.d * FearlessGridWitness.S^2 ≤
        (v.b-v.a)*(v.p-v.n-E)*v.u := by
      simpa only [if_neg hcase] using hI
    have hReal : (v.d:ℝ)*s^2 ≤
        (((v.b-v.a:ℤ):ℝ)) *
        ((((v.p-v.n:ℤ):ℝ))-(E:ℝ)) * (v.u:ℝ) := by
      have hh := (Int.cast_le (R:=ℝ)).mpr hInt
      simpa [s] using hh
    have hh := scale3_any s (v.d:ℝ) ((v.b-v.a:ℤ):ℝ)
        ((v.p-v.n:ℤ):ℝ) (E:ℝ) (v.u:ℝ) hs hReal
    have hr : ¬ 0 ≤ (((v.p-v.n:ℤ):ℝ))/s - (E:ℝ)/s :=
      fun h => hcase (hSign.mpr h)
    rw [if_neg hr]
    simpa [s] using hh

private theorem lowerWeighted_mono_var
    (L M w0 w1 : ℝ) (hLM:L≤M) (h0:0≤w0) (h01:w0≤w1) :
    lowerWeighted L w0 w1 ≤ lowerWeighted M w0 w1 := by
  unfold lowerWeighted
  by_cases hL : 0 ≤ L
  · have hM : 0 ≤ M := hL.trans hLM
    simp only [if_pos hL,if_pos hM]
    exact mul_le_mul_of_nonneg_right hLM h0
  · by_cases hM : 0 ≤ M
    · simp only [if_neg hL,if_pos hM]
      have hneg : L ≤ 0 := le_of_lt (lt_of_not_ge hL)
      have hpos : 0 ≤ M*w0 := mul_nonneg hM h0
      have hle : L*w1 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg (h0.trans h01)
      exact hle.trans hpos
    · simp only [if_neg hL,if_neg hM]
      exact mul_le_mul_of_nonneg_right hLM (h0.trans h01)

private theorem lowerWeighted_weight_bounds_var
    (L l u w0 w1:ℝ) (hl:l≤w0) (hu:w1≤u) :
    lowerWeighted L l u ≤ lowerWeighted L w0 w1 := by
  unfold lowerWeighted
  by_cases hs : 0 ≤ L
  · simp only [if_pos hs]
    exact mul_le_mul_of_nonneg_left hl hs
  · simp only [if_neg hs]
    exact mul_le_mul_of_nonpos_left hu (le_of_lt (lt_of_not_ge hs))

theorem row_signed_real_fourier_bound_implies_actual_panel_any_error
    (v:FearlessGridWitness.Cell) (E:ℤ)
    (hv : validWithError v E)
    (a:ℕ→ℤ) (T:Finset ℕ) (t0 t1:ℝ)
    (ht0 : t0 = (v.a:ℝ)/(FearlessGridWitness.S:ℝ))
    (ht1 : t1 = (v.b:ℝ)/(FearlessGridWitness.S:ℝ))
    (hlogLo : (v.l:ℝ)/(FearlessGridWitness.S:ℝ) ≤ Real.log t0 ^ 3)
    (hlogHi : Real.log t1 ^ 3 ≤ (v.u:ℝ)/(FearlessGridWitness.S:ℝ))
    (hlogNN : 0 ≤ Real.log t0 ^ 3)
    (hlogMono : Real.log t0 ^ 3 ≤ Real.log t1 ^ 3)
    (hSigned : ((v.p-v.n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      ∑ n ∈ T, GPT6CloseGrid.lowerTerm a FearlessExplicit2605.C t0 t1 n) :
    ((v.d:ℝ)/(FearlessGridWitness.S:ℝ)) ≤
      panelLower a T t0 t1 ((E:ℝ)/(FearlessGridWitness.S:ℝ)) := by
  let s:ℝ := (FearlessGridWitness.S:ℝ)
  let ε:ℝ := (E:ℝ)/s
  let L:ℝ := (((v.p-v.n:ℤ):ℝ))/s - ε
  let M:ℝ := (∑ n ∈ T,
      GPT6CloseGrid.lowerTerm a FearlessExplicit2605.C t0 t1 n)-ε
  have hLM : L≤M := sub_le_sub_right hSigned _
  have hw := lowerWeighted_weight_bounds_var L
       ((v.l:ℝ)/s) ((v.u:ℝ)/s)
       (Real.log t0 ^ 3) (Real.log t1 ^ 3)
       hlogLo hlogHi
  have hm := lowerWeighted_mono_var L M
      (Real.log t0 ^ 3) (Real.log t1 ^ 3)
      hLM hlogNN hlogMono
  have hwidth : 0 ≤ t1-t0 := by
    rw [ht0,ht1]
    have hb : (v.a:ℝ) ≤ (v.b:ℝ) := by exact_mod_cast hv.2.1
    have hs : (0:ℝ)<s := by norm_num [s,FearlessGridWitness.S]
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_right hb hs.le
  have hstep : (t1-t0)*
        lowerWeighted L ((v.l:ℝ)/s) ((v.u:ℝ)/s) ≤
      (t1-t0)*lowerWeighted M
        (Real.log t0 ^ 3) (Real.log t1 ^ 3) :=
    mul_le_mul_of_nonneg_left (hw.trans hm) hwidth
  have hrecord := valid_cell_real_lower_any_error v E hv
  have hwidthEq : (((v.b-v.a:ℤ):ℝ)/s) = t1-t0 := by
    rw [ht0,ht1]
    push_cast
    ring
  have hrecord' : ((v.d:ℝ)/s) ≤ (t1-t0)*
      lowerWeighted L ((v.l:ℝ)/s) ((v.u:ℝ)/s) := by
    rw [hwidthEq] at hrecord
    change ((v.d:ℝ)/s) ≤ (t1-t0)*L*
      (if 0≤L then ((v.l:ℝ)/s) else ((v.u:ℝ)/s)) at hrecord
    unfold lowerWeighted
    split_ifs at hrecord ⊢ <;> simpa [mul_assoc] using hrecord
  exact hrecord'.trans hstep

#print axioms valid_cell_real_lower_any_error
#print axioms row_signed_real_fourier_bound_implies_actual_panel_any_error
end GPT6FastHarness
