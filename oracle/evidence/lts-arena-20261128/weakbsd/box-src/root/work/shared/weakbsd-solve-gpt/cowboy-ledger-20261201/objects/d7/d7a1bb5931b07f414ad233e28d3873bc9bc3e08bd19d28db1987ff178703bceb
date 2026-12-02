import FormalConjectures.WeakBSDPriv.E32Close
set_option linter.style.longLine false
set_option maxHeartbeats 1000000
open HurwitzZeta Filter

namespace E9G

lemma two_exp_lt {A B : ℝ} (h : A + 1 ≤ B) : 2 * Real.exp (-B) < Real.exp (-A) := by
  have h1 : Real.exp (-B) ≤ Real.exp (-A) * Real.exp (-1) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h2 : 2 * Real.exp (-1) < 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    rw [Real.exp_neg]
    have hp := Real.exp_pos 1
    rw [mul_inv_lt_iff₀ hp]; linarith
  have hA := Real.exp_pos (-A)
  nlinarith

theorem D_pos_large {x : ℝ} (hx : 4 ≤ x) :
    0 < evenKernel ((1 / 6 : ℝ) : UnitAddCircle) x - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  have hx0 : 0 < x := by linarith
  have h := ((hasSum_int_evenKernel (1 / 6) hx0).sub (hasSum_int_evenKernel (1 / 3) hx0)).nat_add_neg_add_one
  have hterm : ∀ j : ℕ, 0 < (Real.exp (-Real.pi * (((j : ℤ) : ℝ) + 1 / 6) ^ 2 * x) - Real.exp (-Real.pi * (((j : ℤ) : ℝ) + 1 / 3) ^ 2 * x))
      + (Real.exp (-Real.pi * (((-((j : ℤ) + 1) : ℤ) : ℝ) + 1 / 6) ^ 2 * x) - Real.exp (-Real.pi * (((-((j : ℤ) + 1) : ℤ) : ℝ) + 1 / 3) ^ 2 * x)) := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast
    have hpi := Real.pi_gt_three
    have k1 := two_exp_lt (A := Real.pi * ((j : ℝ) + 1 / 6) ^ 2 * x) (B := Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x)
      (by nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hj) hx0.le])
    have k2 : Real.exp (-(Real.pi * ((j : ℝ) + 2 / 3) ^ 2 * x)) ≤ Real.exp (-(Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hj) hx0.le, mul_pos Real.pi_pos hx0]
    have k3 := Real.exp_pos (-(Real.pi * ((j : ℝ) + 5 / 6) ^ 2 * x))
    have e1 : -Real.pi * ((j : ℝ) + 1 / 6) ^ 2 * x = -(Real.pi * ((j : ℝ) + 1 / 6) ^ 2 * x) := by ring
    have e2 : -Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x = -(Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x) := by ring
    have e3 : -Real.pi * (-((j : ℝ) + 1) + 1 / 6) ^ 2 * x = -(Real.pi * ((j : ℝ) + 5 / 6) ^ 2 * x) := by ring
    have e4 : -Real.pi * (-((j : ℝ) + 1) + 1 / 3) ^ 2 * x = -(Real.pi * ((j : ℝ) + 2 / 3) ^ 2 * x) := by ring
    rw [e1, e2, e3, e4]
    linarith
  rw [← h.tsum_eq]
  exact lt_of_lt_of_le (hterm 0) (h.summable.le_tsum 0 (fun j _ => (hterm j).le))

theorem cosK_hasSum (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℤ => Real.cos (2 * Real.pi * a * n) * Real.exp (-Real.pi * n ^ 2 * y))
      (cosKernel (a : UnitAddCircle) y) := by
  have h := (hasSum_int_cosKernel a hy).mapL Complex.reCLM
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
  convert h using 1
  funext n
  have e : 2 * ↑Real.pi * Complex.I * (a : ℂ) * (n : ℂ) = ((2 * Real.pi * a * n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem int_even_odd {f : ℤ → ℝ} {a b : ℝ} (he : HasSum (fun k : ℤ => f (2 * k)) a)
    (ho : HasSum (fun k : ℤ => f (2 * k + 1)) b) : HasSum f (a + b) := by
  have i1 : Function.Injective (fun k : ℤ => 2 * k) := fun x y h => by simp only at h; omega
  have i2 : Function.Injective (fun k : ℤ => 2 * k + 1) := fun x y h => by simp only at h; omega
  have hc : IsCompl (Set.range (fun k : ℤ => 2 * k)) (Set.range (fun k : ℤ => 2 * k + 1)) := by
    constructor
    · rw [Set.disjoint_left]; rintro x ⟨u, rfl⟩ ⟨v, hv⟩; simp only at hv; omega
    · rw [codisjoint_iff_le_sup]; intro x _
      rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
  exact HasSum.add_isCompl hc ((i1.hasSum_range_iff).mpr he) ((i2.hasSum_range_iff).mpr ho)

theorem int_mod3 {f : ℤ → ℝ} {a b c : ℝ} (h0 : HasSum (fun k : ℤ => f (3 * k)) a)
    (h1 : HasSum (fun k : ℤ => f (3 * k + 1)) b) (h2 : HasSum (fun k : ℤ => f (3 * k + 2)) c) :
    HasSum f (a + b + c) := by
  have i0 : Function.Injective (fun k : ℤ => 3 * k) := fun x y h => by simp only at h; omega
  have i1 : Function.Injective (fun k : ℤ => 3 * k + 1) := fun x y h => by simp only at h; omega
  have i2 : Function.Injective (fun k : ℤ => 3 * k + 2) := fun x y h => by simp only at h; omega
  have hd : Disjoint (Set.range (fun k : ℤ => 3 * k)) (Set.range (fun k : ℤ => 3 * k + 1)) := by
    rw [Set.disjoint_left]; rintro x ⟨u, rfl⟩ ⟨v, hv⟩; simp only at hv; omega
  have h01 := HasSum.add_disjoint hd ((i0.hasSum_range_iff).mpr h0) ((i1.hasSum_range_iff).mpr h1)
  have hc : IsCompl (Set.range (fun k : ℤ => 3 * k) ∪ Set.range (fun k : ℤ => 3 * k + 1))
      (Set.range (fun k : ℤ => 3 * k + 2)) := by
    constructor
    · rw [Set.disjoint_left]; rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩) ⟨v, hv⟩ <;> simp only at hv <;> omega
    · rw [codisjoint_iff_le_sup]; intro x _
      have h3 : x = 3 * (x / 3) ∨ x = 3 * (x / 3) + 1 ∨ x = 3 * (x / 3) + 2 := by omega
      rcases h3 with h | h | h
      · exact Or.inl (Or.inl ⟨x / 3, h.symm⟩)
      · exact Or.inl (Or.inr ⟨x / 3, h.symm⟩)
      · exact Or.inr ⟨x / 3, h.symm⟩
  exact HasSum.add_isCompl hc h01 ((i2.hasSum_range_iff).mpr h2)

noncomputable def phiC (y : ℝ) (n : ℤ) : ℝ :=
  (Real.cos (2 * Real.pi * (1 / 6) * n) - Real.cos (2 * Real.pi * (1 / 3) * n)) * Real.exp (-Real.pi * n ^ 2 * y)

lemma cos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

lemma phiC_even (y : ℝ) (k : ℤ) : phiC y (2 * k) = 0 := by
  unfold phiC
  rw [show 2 * Real.pi * (1 / 3) * ((2 * k : ℤ) : ℝ) = -(2 * Real.pi * (1 / 6) * ((2 * k : ℤ) : ℝ)) + k * (2 * Real.pi) by
    push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  ring

lemma phiC_1 (y : ℝ) (m : ℤ) : phiC y (2 * (3 * m) + 1) = Real.exp (-Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y) := by
  unfold phiC
  rw [show 2 * Real.pi * (1 / 6) * ((2 * (3 * m) + 1 : ℤ) : ℝ) = Real.pi / 3 + m * (2 * Real.pi) by push_cast; ring,
    show 2 * Real.pi * (1 / 3) * ((2 * (3 * m) + 1 : ℤ) : ℝ) = 2 * Real.pi / 3 + ((2 * m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_three, cos23]
  push_cast; ring_nf

lemma phiC_3 (y : ℝ) (m : ℤ) : phiC y (2 * (3 * m + 1) + 1) = -(2 * Real.exp (-Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y)) := by
  unfold phiC
  rw [show 2 * Real.pi * (1 / 6) * ((2 * (3 * m + 1) + 1 : ℤ) : ℝ) = Real.pi + m * (2 * Real.pi) by push_cast; ring,
    show 2 * Real.pi * (1 / 3) * ((2 * (3 * m + 1) + 1 : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_int_mul_two_pi, Real.cos_pi]
  push_cast; ring_nf

lemma phiC_5 (y : ℝ) (m : ℤ) : phiC y (2 * (3 * m + 2) + 1) = Real.exp (-Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y) := by
  unfold phiC
  rw [show 2 * Real.pi * (1 / 6) * ((2 * (3 * m + 2) + 1 : ℤ) : ℝ) = -(Real.pi / 3) + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    show 2 * Real.pi * (1 / 3) * ((2 * (3 * m + 2) + 1 : ℤ) : ℝ) = -(2 * Real.pi / 3) + ((2 * m + 2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_neg, Real.cos_pi_div_three, cos23]
  push_cast; ring_nf

lemma gpos {y : ℝ} (hy : 1 / 4 ≤ y) (m : ℤ) :
    0 < Real.exp (-Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y) - 2 * Real.exp (-Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y)
      + Real.exp (-Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y) := by
  have hpi := Real.pi_gt_three
  have hy0 : 0 < y := by linarith
  have hpy : 0 < Real.pi * y := mul_pos Real.pi_pos hy0
  have r1 : -Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y = -(Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y) := by ring
  have r3 : -Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y = -(Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y) := by ring
  have r5 : -Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y = -(Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y) := by ring
  rw [r1, r3, r5]
  have p1 := Real.exp_pos (-(Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y))
  have p5 := Real.exp_pos (-(Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y))
  rcases le_or_gt 0 m with h | h
  · have hm : (0 : ℝ) ≤ m := by exact_mod_cast h
    have k := two_exp_lt (A := Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y) (B := Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y)
      (by nlinarith [mul_nonneg hpy.le hm])
    linarith
  · have hm : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have k := two_exp_lt (A := Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y) (B := Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y)
      (by nlinarith [mul_nonneg hpy.le (show (0 : ℝ) ≤ -1 - m by linarith)])
    linarith

theorem C_pos {y : ℝ} (hy : 1 / 4 ≤ y) :
    0 < cosKernel ((1 / 6 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 3 : ℝ) : UnitAddCircle) y := by
  have hy0 : 0 < y := by linarith
  have hφ : HasSum (phiC y) (cosKernel ((1 / 6 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 3 : ℝ) : UnitAddCircle) y) := by
    have := (cosK_hasSum (1 / 6) hy0).sub (cosK_hasSum (1 / 3) hy0)
    have e : phiC y = fun n : ℤ => Real.cos (2 * Real.pi * (1 / 6) * n) * Real.exp (-Real.pi * n ^ 2 * y)
        - Real.cos (2 * Real.pi * (1 / 3) * n) * Real.exp (-Real.pi * n ^ 2 * y) := by
      funext n; unfold phiC; ring
    rw [e]; exact this
  have inj : ∀ r : ℤ, Function.Injective (fun m : ℤ => 2 * (3 * m + r) + 1) := fun r x z h => by simp only at h; omega
  have inj0 : Function.Injective (fun m : ℤ => 2 * (3 * m) + 1) := fun x z h => by simp only at h; omega
  have s0 : Summable (fun m : ℤ => phiC y (2 * (3 * m) + 1)) := hφ.summable.comp_injective inj0
  have s1 : Summable (fun m : ℤ => phiC y (2 * (3 * m + 1) + 1)) := hφ.summable.comp_injective (inj 1)
  have s2 : Summable (fun m : ℤ => phiC y (2 * (3 * m + 2) + 1)) := hφ.summable.comp_injective (inj 2)
  have hodd := int_mod3 (f := fun k : ℤ => phiC y (2 * k + 1)) s0.hasSum s1.hasSum s2.hasSum
  have heven : HasSum (fun k : ℤ => phiC y (2 * k)) 0 := by
    have : (fun k : ℤ => phiC y (2 * k)) = fun _ => 0 := funext (phiC_even y)
    rw [this]; exact hasSum_zero
  have hall := int_even_odd heven hodd
  rw [hφ.unique hall, zero_add]
  have hg := (s0.hasSum.add s1.hasSum).add s2.hasSum
  rw [← hg.tsum_eq]
  have hterm : ∀ m : ℤ, 0 < phiC y (2 * (3 * m) + 1) + phiC y (2 * (3 * m + 1) + 1) + phiC y (2 * (3 * m + 2) + 1) := by
    intro m; rw [phiC_1, phiC_3, phiC_5]; have := gpos hy m; linarith
  exact lt_of_lt_of_le (hterm 0) (hg.summable.le_tsum 0 (fun j _ => (hterm j).le))

theorem D_pos {x : ℝ} (hx : 0 < x) :
    0 < evenKernel ((1 / 6 : ℝ) : UnitAddCircle) x - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  rcases le_or_gt 4 x with h | h
  · exact D_pos_large h
  · rw [evenKernel_functional_equation, evenKernel_functional_equation (x := x), ← mul_sub]
    exact mul_pos (by positivity) (C_pos (one_div_le_one_div_of_le hx h.le))

end E9G

#print axioms E9G.D_pos
