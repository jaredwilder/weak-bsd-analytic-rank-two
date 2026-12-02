import FormalConjectures.Millennium.BSD
/-! /solve step 2 (/thinkbigger) shot 3: CM route, weight-2 kernel.
For a CM curve over Q(i), theta of (a+bi) splits into products of 1D Hurwitz kernels; the product of an
even and an odd kernel transforms with weight 1/2 + 3/2 = 2, the weight of an elliptic curve's form. -/
open HurwitzZeta

theorem cmKernel_functional_equation (a b : UnitAddCircle) {x : ℝ} (hx : 0 < x) :
    evenKernel a x * oddKernel b x = (x ^ (2 : ℝ))⁻¹ * (cosKernel a (1 / x) * sinKernel b (1 / x)) := by
  rw [evenKernel_functional_equation, oddKernel_functional_equation]
  have h1 : x ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 2) = x ^ (2 : ℝ) := by
    rw [← Real.rpow_add hx]; norm_num
  have h2 : 0 < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx _
  have h3 : 0 < x ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hx _
  rw [← h1]
  field_simp
