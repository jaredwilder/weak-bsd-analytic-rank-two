import FearlessSemiprimeNorm
/-! An inert-prime norm-form Fourier identity at p=31, valid for every
primitive additive character. No cyclotomic approximate calculation. -/
namespace GPT62AuxTwist
open Complex ZMod
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem norm31_zero : ∀ a b : ZMod 31, a^2+b^2=0 → a=0 ∧ b=0 := by decide

theorem row31 : ∀ x : ZMod 31, (∑ y : ZMod 31,
    quadraticChar (ZMod 31) (x^2+y^2)) = if x=0 then (30:ℤ) else -1 := by decide

theorem row31_complex (x : ZMod 31) :
    (∑ y : ZMod 31, (quadraticChar (ZMod 31) (x^2+y^2):ℂ)) =
      if x=0 then (30:ℂ) else -1 := by
  exact_mod_cast row31 x

theorem row31_fourier (ψ : AddChar (ZMod 31) ℂ) (hψ : ψ ≠ 1) :
    (∑ x : ZMod 31, ∑ y : ZMod 31,
      (quadraticChar (ZMod 31) (x^2+y^2):ℂ) * ψ x) = 31 := by
  have hh (x : ZMod 31) : (if x=0 then (30:ℂ) else -1) * ψ x =
      (if x=0 then (31:ℂ) else 0) - ψ x := by
    by_cases h : x=0
    · subst h; simp; norm_num
    · simp [h]
  simp_rw [← Finset.sum_mul, row31_complex, hh]
  rw [Finset.sum_sub_distrib, AddChar.sum_eq_zero_of_ne_one hψ]
  simp

theorem norm_sum_31 (ψ : AddChar (ZMod 31) ℂ) (hψ : ψ.IsPrimitive) (a b : ZMod 31) :
    (∑ x : ZMod 31, ∑ y : ZMod 31,
      (quadraticChar (ZMod 31) (x^2+y^2):ℂ) * ψ (a*x+b*y)) =
        (quadraticChar (ZMod 31) (a^2+b^2):ℂ) * 31 := by
  by_cases hN : a^2+b^2=0
  · obtain ⟨ha,hb⟩ := norm31_zero a b hN
    subst a; subst b
    simp only [zero_mul, add_zero, AddChar.map_zero_eq_one, mul_one, zero_pow,
      quadraticChar_zero, Int.cast_zero]
    simp_rw [row31_complex]
    have h : ∀ x : ZMod 31, (if x=0 then (30:ℂ) else -1) =
        (if x=0 then (31:ℂ) else 0)-1 := by intro x; split <;> norm_num
    simp_rw [h,Finset.sum_sub_distrib]
    simp
  · let N := a^2+b^2
    have hn : N ≠ 0 := hN
    let e : (ZMod 31 × ZMod 31) ≃ (ZMod 31 × ZMod 31) :=
      { toFun := fun uv => (a*uv.1-b*uv.2,b*uv.1+a*uv.2)
        invFun := fun xy => ((a*xy.1+b*xy.2)/N,(-b*xy.1+a*xy.2)/N)
        left_inv := fun uv => by
          apply Prod.ext <;> dsimp only <;> field_simp <;> dsimp [N] <;> ring
        right_inv := fun xy => by
          apply Prod.ext <;> dsimp only <;> field_simp <;> dsimp [N] <;> ring }
    have key (u v : ZMod 31) :
      (quadraticChar (ZMod 31) ((a*u-b*v)^2+(b*u+a*v)^2):ℂ) *
        ψ (a*(a*u-b*v)+b*(b*u+a*v)) =
      (quadraticChar (ZMod 31) N:ℂ) *
        ((quadraticChar (ZMod 31) (u^2+v^2):ℂ) * (ψ.mulShift N) u) := by
      rw [show (a*u-b*v)^2+(b*u+a*v)^2=N*(u^2+v^2) by dsimp [N]; ring,
        show a*(a*u-b*v)+b*(b*u+a*v)=N*u by dsimp [N]; ring,
        map_mul, Int.cast_mul, AddChar.mulShift_apply]
      ring
    rw [← Fintype.sum_prod_type', ← e.sum_comp, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_mk, key]
    simp_rw [← Finset.mul_sum]
    rw [row31_fourier (ψ.mulShift N) (hψ hn)]

#print axioms norm31_zero
#print axioms row31
#print axioms norm_sum_31
end GPT62AuxTwist
