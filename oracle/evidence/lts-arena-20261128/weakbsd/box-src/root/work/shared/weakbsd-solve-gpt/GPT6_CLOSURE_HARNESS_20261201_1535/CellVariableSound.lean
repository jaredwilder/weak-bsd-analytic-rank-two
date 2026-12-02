import Adaptive25kWitness
import CellRealSound
/-!
CERTIFIED arbitrary integer Fourier-error scale for a single panel.
Instead of trusting Python's variable-error row arithmetic, reinterpret
it as the original already-proved integer Cell.valid predicate after
an exact integer translation of its negative Fourier bound. Lean
proves that this is mathematically identical to the true real weighted
integrand lower bound with arbitrary rational epsNum / S.
-/
namespace GPT6Fast25K
open FearlessGridWitness GPT6Strike
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- Carry an arbitrary epsilon into the fixed 1/10000 canonical integer
validity checker, without changing panel geometry or integrand lower. -/
def canonical (v : Cell) (epsNum : ℤ) : Cell :=
  {v with n := v.n + epsNum - FearlessGridWitness.S / 10000}

theorem canonical_valid (v : Cell) (epsNum : ℤ)
    (hv : validVariable v epsNum) : valid (canonical v epsNum) := by
  obtain ⟨ha,hb,hl,hu,hbound⟩ := hv
  unfold valid canonical
  refine ⟨ha,hb,hl,hu,?_⟩
  have heq : v.p - (v.n + epsNum - FearlessGridWitness.S/10000) -
      FearlessGridWitness.S/10000 = v.p-v.n-epsNum := by ring
  simpa only [heq] using hbound

private theorem exact_small_epsilon :
    (((FearlessGridWitness.S/10000:ℤ):ℝ)) /
      (FearlessGridWitness.S:ℝ) = 1/10000 := by
  norm_num [FearlessGridWitness.S]

/-- Reuses the original trusted scaled integer panel lemma, but the
true epsilon can now vary arbitrarily from interval to interval. -/
theorem validVariable_real_lower (v : Cell) (epsNum : ℤ)
    (hv : validVariable v epsNum) :
    ((v.d:ℝ)/(FearlessGridWitness.S:ℝ)) ≤
      (((v.b-v.a:ℤ):ℝ)/(FearlessGridWitness.S:ℝ)) *
      ((((v.p-v.n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ)) -
         (epsNum:ℝ)/(FearlessGridWitness.S:ℝ)) *
      (if 0 ≤ (((v.p-v.n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ)) -
         (epsNum:ℝ)/(FearlessGridWitness.S:ℝ)
        then ((v.l:ℝ)/(FearlessGridWitness.S:ℝ))
        else ((v.u:ℝ)/(FearlessGridWitness.S:ℝ))) := by
  have h := GPT6Strike.valid_cell_real_lower (canonical v epsNum)
    (canonical_valid v epsNum hv)
  unfold canonical at h
  have heq :
      ((((v.p-(v.n+epsNum-FearlessGridWitness.S/10000):ℤ):ℝ)) /
        (FearlessGridWitness.S:ℝ)) - 1/10000 =
        ((((v.p-v.n:ℤ):ℝ))/(FearlessGridWitness.S:ℝ)) -
        (epsNum:ℝ)/(FearlessGridWitness.S:ℝ) := by
    simp only [Int.cast_sub,Int.cast_add,sub_div,add_div]
    rw [exact_small_epsilon]
    ring
  simpa only [heq] using h

#print axioms canonical_valid
#print axioms validVariable_real_lower
end GPT6Fast25K
