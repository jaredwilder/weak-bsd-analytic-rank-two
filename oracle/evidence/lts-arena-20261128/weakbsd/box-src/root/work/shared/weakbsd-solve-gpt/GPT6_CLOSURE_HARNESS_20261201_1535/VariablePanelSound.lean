import CellVariableSound
import SignedOriginalPanelCore
import VariableToleranceGrid
/-! True arbitrary-variable-ε real signed interval soundness. Builds
on the previous fixed epsilon geometric sign lemmas, but makes every
new 25K cell's epsilon explicit and checks its integer validity. -/
namespace GPT6Fast25K
open FearlessGridWitness GPT6CloseGrid GPT6CloseRankThree
open FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem lowerWeighted_mono
    (L M w0 w1 : ℝ)
    (hLM : L ≤ M) (h0:0≤w0) (h01:w0≤w1) :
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
      have hle : L*w1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (h0.trans h01)
      exact hle.trans hpos
    · simp only [if_neg hL,if_neg hM]
      exact mul_le_mul_of_nonneg_right hLM (h0.trans h01)

private theorem lowerWeighted_weight_bounds
    (L l u w0 w1 : ℝ)
    (hl:l≤w0) (hu:w1≤u) :
    lowerWeighted L l u ≤ lowerWeighted L w0 w1 := by
  unfold lowerWeighted
  by_cases hs : 0 ≤ L
  · simp only [if_pos hs]
    exact mul_le_mul_of_nonneg_left hl hs
  · simp only [if_neg hs]
    exact mul_le_mul_of_nonpos_left hu (le_of_lt (lt_of_not_ge hs))

/-- The indispensable bridge from original integer record valid(v)
    plus REAL logarithm endpoint bounds and one finite signed Euler
    polynomial lower inequality, to the actual analytic E2605
    panelLower inequality. All significant sign cases are proved. -/
theorem row_variable_fourier_bound_implies_actual_panel
    (v : FearlessGridWitness.Cell) (epsNum : ℤ)
    (hv : validVariable v epsNum)
    (a : ℕ → ℤ) (T : Finset ℕ) (t0 t1 eps : ℝ)
    (hEps : ((epsNum:ℝ)/(FearlessGridWitness.S:ℝ)) = eps)
    (ht0 : t0 = (v.a:ℝ)/(FearlessGridWitness.S:ℝ))
    (ht1 : t1 = (v.b:ℝ)/(FearlessGridWitness.S:ℝ))
    (hlogLo : (v.l:ℝ)/(FearlessGridWitness.S:ℝ) ≤
      Real.log t0 ^ 3)
    (hlogHi : Real.log t1 ^ 3 ≤
      (v.u:ℝ)/(FearlessGridWitness.S:ℝ))
    (hlogNN : 0 ≤ Real.log t0 ^ 3)
    (hlogMono : Real.log t0 ^ 3 ≤ Real.log t1 ^ 3)
    (hSigned : ((v.p-v.n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      ∑ n ∈ T, GPT6CloseGrid.lowerTerm a FearlessExplicit2605.C t0 t1 n) :
    ((v.d:ℝ)/(FearlessGridWitness.S:ℝ)) ≤
      GPT6CloseRankThree.panelLower a T t0 t1 eps := by
  let S : ℝ := (FearlessGridWitness.S:ℝ)
  let L : ℝ := ((v.p-v.n:ℤ):ℝ)/S - eps
  let M : ℝ :=
    (∑ n ∈ T, GPT6CloseGrid.lowerTerm a FearlessExplicit2605.C t0 t1 n) - eps
  have hLM : L ≤ M := sub_le_sub_right hSigned _
  have hw := lowerWeighted_weight_bounds L
    ((v.l:ℝ)/S) ((v.u:ℝ)/S)
    (Real.log t0 ^ 3) (Real.log t1 ^ 3)
    hlogLo hlogHi
  have hm := lowerWeighted_mono L M
    (Real.log t0 ^ 3) (Real.log t1 ^ 3)
    hLM hlogNN hlogMono
  have hwidth : 0 ≤ t1-t0 := by
    rw [ht0,ht1]
    have hb : (v.a:ℝ) ≤ (v.b:ℝ) := by exact_mod_cast hv.2.1
    have hs : (0:ℝ)<S := by norm_num [S,FearlessGridWitness.S]
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_right hb hs.le
  have hstep : (t1-t0) *
        lowerWeighted L ((v.l:ℝ)/S) ((v.u:ℝ)/S) ≤
      (t1-t0) * lowerWeighted M
        (Real.log t0 ^ 3) (Real.log t1 ^ 3) :=
    mul_le_mul_of_nonneg_left (hw.trans hm) hwidth
  have hrecord := GPT6Fast25K.validVariable_real_lower v epsNum hv
  rw [hEps] at hrecord
  have hwidthEq : (((v.b-v.a:ℤ):ℝ)/S) = (t1-t0) := by
    rw [ht0,ht1]
    push_cast
    ring
  have hrecord' : ((v.d:ℝ)/S) ≤
      (t1-t0) *
        lowerWeighted L ((v.l:ℝ)/S) ((v.u:ℝ)/S) := by
    rw [hwidthEq] at hrecord
    change ((v.d:ℝ)/S) ≤ (t1-t0) *
        L*(if 0≤L then ((v.l:ℝ)/S) else ((v.u:ℝ)/S)) at hrecord
    unfold lowerWeighted
    split_ifs at hrecord ⊢ <;> simpa [mul_assoc] using hrecord
  exact hrecord'.trans hstep


#print axioms row_variable_fourier_bound_implies_actual_panel
end GPT6Fast25K
