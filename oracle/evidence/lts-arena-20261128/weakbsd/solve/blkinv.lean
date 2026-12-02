import Mathlib

open HurwitzZeta

/-- one block inverts: evenKernel(a,1/x)·oddKernel(b,1/x) = x²·cosKernel(a,x)·sinKernel(b,x) for x > 0. -/
theorem block_inv (a b : UnitAddCircle) (x : ℝ) (hx : 0 < x) :
    evenKernel a (1 / x) * oddKernel b (1 / x) = x ^ 2 * (cosKernel a x * sinKernel b x) := by
  rw [evenKernel_functional_equation, oddKernel_functional_equation, one_div_one_div]
  have h1 : (1 / x) ^ ((1 : ℝ) / 2) * (1 / x) ^ ((3 : ℝ) / 2) = (x ^ (2 : ℝ))⁻¹ := by
    rw [← Real.rpow_add (by positivity), Real.div_rpow zero_le_one hx.le, Real.one_rpow, one_div]; norm_num
  have e : 1 / (1 / x) ^ ((1 : ℝ) / 2) * (1 / (1 / x) ^ ((3 : ℝ) / 2)) = x ^ (2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, h1, one_div, inv_inv]
  have e2 : x ^ (2 : ℝ) = x ^ 2 := by norm_cast
  calc (1 / (1 / x) ^ ((1 : ℝ) / 2) * cosKernel a x) * (1 / (1 / x) ^ ((3 : ℝ) / 2) * sinKernel b x)
      = (1 / (1 / x) ^ ((1 : ℝ) / 2) * (1 / (1 / x) ^ ((3 : ℝ) / 2))) * (cosKernel a x * sinKernel b x) := by ring
    _ = x ^ 2 * (cosKernel a x * sinKernel b x) := by rw [e, e2]

/-- THE INVERSION STEP of the E_5 FE, any finite weighted family of theta blocks: the even/odd block sum at 1/x is x²
    times the cos/sin block sum at x. -/
theorem block_sum_inv {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a b : ι → UnitAddCircle) (x : ℝ) (hx : 0 < x) :
    ∑ i ∈ S, w i * (evenKernel (a i) (1 / x) * oddKernel (b i) (1 / x))
      = x ^ 2 * ∑ i ∈ S, w i * (cosKernel (a i) x * sinKernel (b i) x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [block_inv (a i) (b i) x hx]; ring

#print axioms block_sum_inv
