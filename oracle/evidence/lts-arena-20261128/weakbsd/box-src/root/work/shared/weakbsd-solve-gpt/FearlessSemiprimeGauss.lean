import FearlessOddFamily
namespace FearlessSemiprimeGauss
open Complex ZMod
open scoped BigOperators
set_option maxHeartbeats 10000000

theorem gauss_sq_primitive (p : ℕ) [Fact p.Prime] [NeZero p] (hp4 : p%4=1)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ψ ^ 2 = p := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hne : (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) ≠ 1 := by
    obtain ⟨a0, ha0⟩ := quadraticChar_exists_neg_one hch
    have hu : IsUnit a0 := Ne.isUnit (by rintro rfl; simp at ha0)
    intro h
    have h2 := DFunLike.congr_fun h a0
    rw [MulChar.ringHomComp_apply, MulChar.one_apply hu, ha0] at h2
    norm_num at h2
  have hq : ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)).IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod p)).comp _
  rw [gaussSum_sq hne hq hψ, MulChar.ringHomComp_apply,
    quadraticChar_neg_one hch, ZMod.card p, ZMod.χ₄_nat_one_mod_four hp4]
  simp

theorem norm_sum_primitive (p : ℕ) [Fact p.Prime] [NeZero p] (hp4 : p%4=1)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (a b : ZMod p) :
    ∑ x : ZMod p, ∑ y : ZMod p, (quadraticChar (ZMod p) (x^2+y^2):ℂ) * ψ (a*x+b*y) =
      (quadraticChar (ZMod p) (a^2+b^2):ℂ)*p := by
  rw [FearlessOddFamily.norm_form_gauss p hp4 ψ a b,gauss_sq_primitive p hp4 ψ hψ]

def charLeft {p q : ℕ} (e : ZMod (p*q) ≃+* (ZMod p × ZMod q))
    (ψ : AddChar (ZMod (p*q)) ℂ) : AddChar (ZMod p) ℂ :=
  ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp { toFun := fun x => (x,0), map_zero' := rfl, map_add' := fun _ _ => by simp })

def charRight {p q : ℕ} (e : ZMod (p*q) ≃+* (ZMod p × ZMod q))
    (ψ : AddChar (ZMod (p*q)) ℂ) : AddChar (ZMod q) ℂ :=
  ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp { toFun := fun x => (0,x), map_zero' := rfl, map_add' := fun _ _ => by simp })

theorem char_split {p q : ℕ} (e : ZMod (p*q) ≃+* (ZMod p × ZMod q))
    (ψ : AddChar (ZMod (p*q)) ℂ) (x : ZMod (p*q)) :
    ψ x = charLeft e ψ (e x).1 * charRight e ψ (e x).2 := by
  change _ = ψ (e.symm ((e x).1,0)) * ψ (e.symm (0,(e x).2))
  rw [← AddChar.map_add_eq_mul,← map_add]
  simp

theorem left_primitive {p q : ℕ} [Fact p.Prime] (e : ZMod (p*q) ≃+* (ZMod p × ZMod q))
    (ψ : AddChar (ZMod (p*q)) ℂ) (hψ : ψ.IsPrimitive) : (charLeft e ψ).IsPrimitive := by
  apply AddChar.IsPrimitive.of_ne_one
  intro h
  have hn : e.symm (1,0) ≠ 0 := by
    intro hz
    have hz' := congrArg e hz
    simp at hz'
  apply hψ hn
  ext x
  rw [AddChar.mulShift_apply,AddChar.one_apply]
  have hx := DFunLike.congr_fun h (e x).1
  change ψ (e.symm ((e x).1,0)) = 1 at hx
  have he : x * e.symm (1,0) = e.symm ((e x).1,0) := by
    apply e.injective
    simp [Prod.mul_def]
  exact (congrArg (fun z => ψ z) ((mul_comm _ _).trans he)).trans hx

theorem right_primitive {p q : ℕ} [Fact q.Prime] (e : ZMod (p*q) ≃+* (ZMod p × ZMod q))
    (ψ : AddChar (ZMod (p*q)) ℂ) (hψ : ψ.IsPrimitive) : (charRight e ψ).IsPrimitive := by
  apply AddChar.IsPrimitive.of_ne_one
  intro h
  have hn : e.symm (0,1) ≠ 0 := by
    intro hz
    have hz' := congrArg e hz
    simp at hz'
  apply hψ hn
  ext x
  rw [AddChar.mulShift_apply,AddChar.one_apply]
  have hx := DFunLike.congr_fun h (e x).2
  change ψ (e.symm (0,(e x).2)) = 1 at hx
  have he : x * e.symm (0,1) = e.symm (0,(e x).2) := by
    apply e.injective
    simp [Prod.mul_def]
  exact (congrArg (fun z => ψ z) ((mul_comm _ _).trans he)).trans hx

#print axioms norm_sum_primitive
#print axioms char_split
#print axioms left_primitive
#print axioms right_primitive
end FearlessSemiprimeGauss
