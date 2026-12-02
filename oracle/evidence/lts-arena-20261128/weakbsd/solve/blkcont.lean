import Mathlib

open HurwitzZeta

/-- CONTINUITY INPUT of the E_5 self-dual pair, any finite weighted family of scaled theta blocks: the block sum
    x ↦ Σ_i w_i evenKernel(a_i, l x) oddKernel(b_i, l x) is continuous on (0,∞), also after rescaling x ↦ u x. -/
theorem block_sum_continuousOn {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a b : ι → UnitAddCircle) (l u : ℝ)
    (hl : 0 < l) (hu : 0 < u) :
    ContinuousOn (fun x : ℝ => ∑ i ∈ S, w i * (evenKernel (a i) (l * (u * x)) * oddKernel (b i) (l * (u * x))))
      (Set.Ioi 0) := by
  refine continuousOn_finset_sum S fun i _ => ?_
  have hmap : Set.MapsTo (fun x : ℝ => l * (u * x)) (Set.Ioi 0) (Set.Ioi 0) := fun x hx => by
    have : (0 : ℝ) < x := hx
    show 0 < l * (u * x); positivity
  have hlin : ContinuousOn (fun x : ℝ => l * (u * x)) (Set.Ioi 0) :=
    (continuous_const.mul (continuous_const.mul continuous_id)).continuousOn
  exact continuousOn_const.mul (((continuousOn_evenKernel (a i)).comp hlin hmap).mul
    ((continuousOn_oddKernel (b i)).comp hlin hmap))

#print axioms block_sum_continuousOn
