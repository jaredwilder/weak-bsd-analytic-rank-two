import Mathlib
/-! KBK process r16: the CORE of the 2-isogeny descent map α(P) = x(P) mod squares for y² = x³ + a₂x² + a₄x
(the rank ≤ 1 side for E5's partner y² = x³ + 100x). The chord through (x₁,y₁),(x₂,y₂) with slope λ meets the
curve a third time at x₃ = λ² - a₂ - x₁ - x₂, and x₁·x₂·x₃ = ν² with ν = y₁ - λx₁ (a SQUARE): so α is
multiplicative on collinear triples. Also x(2P) is a square: α kills 2W. -/

theorem chord_product_square {K : Type*} [Field K] (a₂ a₄ x₁ x₂ y₁ y₂ l : K) (hne : x₁ ≠ x₂)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + a₂ * x₁ ^ 2 + a₄ * x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 + a₂ * x₂ ^ 2 + a₄ * x₂)
    (hl : y₂ = l * (x₂ - x₁) + y₁) :
    x₁ * x₂ * (l ^ 2 - a₂ - x₁ - x₂) = (y₁ - l * x₁) ^ 2 := by
  set ν := y₁ - l * x₁ with hν
  have e1 : x₁ ^ 3 + (a₂ - l ^ 2) * x₁ ^ 2 + (a₄ - 2 * l * ν) * x₁ - ν ^ 2 = 0 := by
    rw [hν]; linear_combination -h₁
  have e2 : x₂ ^ 3 + (a₂ - l ^ 2) * x₂ ^ 2 + (a₄ - 2 * l * ν) * x₂ - ν ^ 2 = 0 := by
    rw [hν]; linear_combination -h₂ + (y₂ + l * x₂ + (y₁ - l * x₁)) * hl
  have hQ : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (a₂ - l ^ 2) * (x₁ + x₂) + (a₄ - 2 * l * ν) = 0 := by
    have hm : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (a₂ - l ^ 2) * (x₁ + x₂) + (a₄ - 2 * l * ν)) = 0 := by
      linear_combination e1 - e2
    exact (mul_eq_zero.1 hm).resolve_left (sub_ne_zero.2 hne)
  linear_combination e1 - x₁ * hQ

/-- α(2P) = 1: the x-coordinate of a doubled point on y² = x³ + a₄x is a square. -/
theorem double_x_square {K : Type*} [Field K] (a₄ x y : K) (hy : y ≠ 0) (h : y ^ 2 = x ^ 3 + a₄ * x) :
    ((3 * x ^ 2 + a₄) / (2 * y)) ^ 2 - 2 * x = ((x ^ 2 - a₄) / (2 * y)) ^ 2 := by
  field_simp
  rw [h]
  ring

#print axioms chord_product_square
#print axioms double_x_square
