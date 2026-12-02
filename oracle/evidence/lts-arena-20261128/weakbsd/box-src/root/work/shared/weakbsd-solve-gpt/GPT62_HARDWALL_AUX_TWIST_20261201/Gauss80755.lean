import Gauss31
/-! CRT gluing of split and inert prime norm-form Fourier transforms. -/
namespace GPT62AuxTwist
open Complex ZMod FearlessSemiprimeGauss FearlessSemiprimeNorm
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 521) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

theorem left_primitive_any {p q : ℕ} (e : ZMod (p*q) ≃+* (ZMod p × ZMod q))
    (ψ : AddChar (ZMod (p*q)) ℂ) (hψ : ψ.IsPrimitive) : (charLeft e ψ).IsPrimitive := by
  intro a ha h
  have hn : e.symm (a,0) ≠ 0 := by
    intro hz
    have hz' := congrArg e hz
    simpa [ha] using hz'
  apply hψ hn
  ext x
  rw [AddChar.mulShift_apply,AddChar.one_apply]
  have hx := DFunLike.congr_fun h (e x).1
  change ψ (e.symm (a*(e x).1,0)) = 1 at hx
  have he : e.symm (a,0) * x = e.symm (a*(e x).1,0) := by
    apply e.injective
    simp [Prod.mul_def]
  exact (congrArg (fun z => ψ z) he).trans hx

theorem right_primitive_any {p q : ℕ} (e : ZMod (p*q) ≃+* (ZMod p × ZMod q))
    (ψ : AddChar (ZMod (p*q)) ℂ) (hψ : ψ.IsPrimitive) : (charRight e ψ).IsPrimitive := by
  intro a ha h
  have hn : e.symm (0,a) ≠ 0 := by
    intro hz
    have hz' := congrArg e hz
    simpa [ha] using hz'
  apply hψ hn
  ext x
  rw [AddChar.mulShift_apply,AddChar.one_apply]
  have hx := DFunLike.congr_fun h (e x).2
  change ψ (e.symm (0,a*(e x).2)) = 1 at hx
  have he : e.symm (0,a) * x = e.symm (0,a*(e x).2) := by
    apply e.injective
    simp [Prod.mul_def]
  exact (congrArg (fun z => ψ z) he).trans hx

theorem chi_crt_any {p q : ℕ} [NeZero p] [NeZero q] [NeZero (p*q)]
    (e : ZMod (p*q) ≃+* (ZMod p × ZMod q)) (z : ZMod (p*q)) :
    chi (p*q) z = chi p (e z).1 * chi q (e z).2 := by
  have hz : z = ((z.val:ℤ):ZMod (p*q)) := by simp
  conv_rhs => rw [hz,map_intCast]
  simp only [Prod.fst_intCast, Prod.snd_intCast]
  rw [chi_int,chi_int]
  exact jacobiSym.mul_right _ _ _

theorem norm_sum_2605 (ψ : AddChar (ZMod 2605) ℂ) (hψ : ψ.IsPrimitive) (a b : ZMod 2605) :
    (∑ x : ZMod 2605, ∑ y : ZMod 2605, (chi 2605 (x^2+y^2):ℂ)*ψ (a*x+b*y)) =
      (chi 2605 (a^2+b^2):ℂ)*2605 := by
  exact norm_sum_semiprime 5 521 (by decide) (by decide) (by decide) ψ hψ a b

theorem chi31_eq (z : ZMod 31) : chi 31 z = quadraticChar (ZMod 31) z := by
  have hz : z = ((z.val:ℤ):ZMod 31) := by simp
  rw [hz,chi_int,← jacobiSym.legendreSym.to_jacobiSym]
  rfl

theorem norm_sum_31_as_chi (ψ : AddChar (ZMod 31) ℂ) (hψ : ψ.IsPrimitive) (a b : ZMod 31) :
    (∑ x : ZMod 31, ∑ y : ZMod 31, (chi 31 (x^2+y^2):ℂ)*ψ (a*x+b*y)) =
      (chi 31 (a^2+b^2):ℂ)*31 := by
  simp_rw [chi31_eq]
  exact norm_sum_31 ψ hψ a b

theorem norm_sum_80755 (ψ : AddChar (ZMod 80755) ℂ) (hψ : ψ.IsPrimitive) (a b : ZMod 80755) :
    (∑ x : ZMod 80755, ∑ y : ZMod 80755, (chi 80755 (x^2+y^2):ℂ)*ψ (a*x+b*y)) =
      (chi 80755 (a^2+b^2):ℂ)*80755 := by
  let e := ZMod.chineseRemainder (m := 2605) (n := 31) (by decide)
  let ψp := charLeft e ψ
  let ψq := charRight e ψ
  have hp := left_primitive_any e ψ hψ
  have hq := right_primitive_any e ψ hψ
  let F (x y : ZMod 2605) := (chi 2605 (x^2+y^2):ℂ) * ψp ((e a).1*x+(e b).1*y)
  let G (x y : ZMod 31) := (chi 31 (x^2+y^2):ℂ) * ψq ((e a).2*x+(e b).2*y)
  have he (x y : ZMod 80755) : (chi 80755 (x^2+y^2):ℂ)*ψ (a*x+b*y) =
      F (e x).1 (e y).1 * G (e x).2 (e y).2 := by
    rw [chi_crt_any e, char_split e ψ (a*x+b*y)]
    simp only [map_add,map_mul,map_pow,Prod.fst_add,Prod.snd_add,Prod.fst_mul,Prod.snd_mul,pow_two,Prod.fst_mul,Prod.snd_mul,Int.cast_mul,F,G,ψp,ψq]
    ring
  simp_rw [he]
  have hprod :
      (∑ x : ZMod 80755, ∑ y : ZMod 80755, F (e x).1 (e y).1 * G (e x).2 (e y).2) =
      (∑ x : ZMod 2605, ∑ y : ZMod 2605, F x y) * (∑ x : ZMod 31, ∑ y : ZMod 31, G x y) := by
    rw [← e.toEquiv.symm.sum_comp]
    change (∑ x : ZMod 2605 × ZMod 31, ∑ y : ZMod 80755, F (e (e.symm x)).1 (e y).1 * G (e (e.symm x)).2 (e y).2) = _
    simp only [RingEquiv.apply_symm_apply]
    have hinner (x : ZMod 2605 × ZMod 31) :
        (∑ y : ZMod 80755, F x.1 (e y).1 * G x.2 (e y).2) =
        (∑ yp : ZMod 2605, F x.1 yp) * (∑ yq : ZMod 31, G x.2 yq) := by
      rw [← e.toEquiv.symm.sum_comp]
      change (∑ y : ZMod 2605 × ZMod 31, F x.1 (e (e.symm y)).1 * G x.2 (e (e.symm y)).2) = _
      simp only [RingEquiv.apply_symm_apply]
      rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
    simp_rw [hinner]
    rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  rw [hprod]
  dsimp only [F,G]
  rw [norm_sum_2605 ψp hp, norm_sum_31_as_chi ψq hq,chi_crt_any e]
  simp only [map_add,map_mul,map_pow,Prod.fst_add,Prod.snd_add,pow_two,Prod.fst_mul,Prod.snd_mul,Int.cast_mul,Nat.cast_mul]
  ring


#print axioms left_primitive_any
#print axioms right_primitive_any
#print axioms chi_crt_any
#print axioms norm_sum_80755
end GPT62AuxTwist
