import SplitBad
namespace BSDExcept
open BSDLift WeierstrassCurve IsDedekindDomain Polynomial
open GPT6CM31TrueMaximalOrderBridge GPT6CM31AllInert GPT6CM31TrueF121
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

def ramEval : CM31modp 31→+*ZMod 31 where
  toFun z:=z.re+16*z.im
  map_zero':=by decide
  map_one':=by decide
  map_add' x y:=by simp [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add];ring
  map_mul' x y:=by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    have h:(16:ZMod 31)^2=16-8 := by decide
    linear_combination -(x.im*y.im)*h

theorem ramEval_surj : Function.Surjective ramEval := by
  intro x
  exact ⟨⟨x,0⟩,by simp [ramEval]⟩

theorem ram_kernel_square (x:CM31modp 31) (hx:ramEval x=0) : x^2=0 := by
  have he : x.re=-(16:ZMod 31)*x.im := by
    change x.re+16*x.im=0 at hx
    linear_combination hx
  apply QuadraticAlgebra.ext
  · rw [pow_two,QuadraticAlgebra.re_mul,he]
    change (-(16:ZMod 31)*x.im)*(-(16:ZMod 31)*x.im)+(-8)*x.im*x.im=0
    have hc:(-(16:ZMod 31))^2+(-8)=0 := by decide
    linear_combination x.im^2*hc
  · rw [pow_two,QuadraticAlgebra.im_mul,he]
    change (-(16:ZMod 31)*x.im)*x.im+x.im*(-(16:ZMod 31)*x.im)+1*x.im*x.im=0
    have hc:-(16:ZMod 31)*2+1=0 := by decide
    linear_combination x.im^2*hc

def ramMap : OK→+*ZMod 31 :=
  ramEval.comp ((true_CM31_actual_ringOfIntegers_modp_ring_equiv 31).toRingHom.comp (Ideal.Quotient.mk (IK 31)))

theorem ramMap_surj : Function.Surjective ramMap :=
  ramEval_surj.comp ((true_CM31_actual_ringOfIntegers_modp_ring_equiv 31).surjective.comp Ideal.Quotient.mk_surjective)

def ramPlace : HeightOneSpectrum OK :=
  ⟨RingHom.ker ramMap,RingHom.ker_isPrime _,by
    intro hbot
    have hm : (31:OK)∈RingHom.ker ramMap := by rw [RingHom.mem_ker,map_ofNat]; decide
    rw [hbot] at hm
    exact (by norm_num : (31:OK)≠0) (show (31:OK)=0 from hm)⟩

theorem ram_unique (v:HeightOneSpectrum OK) (hv:(31:OK)∈v.asIdeal) : v=ramPlace := by
  have hle : RingHom.ker ramMap≤v.asIdeal := by
    intro a ha
    rw [RingHom.mem_ker] at ha
    let e := true_CM31_actual_ringOfIntegers_modp_ring_equiv 31
    have he:ramEval (e ((Ideal.Quotient.mk (IK 31)) a))=0 := ha
    have hs := ram_kernel_square _ he
    rw [←map_pow,←map_zero e] at hs
    have hq := e.injective hs
    rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem] at hq
    have hspan : IK 31≤v.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hv
    have hm : a^2∈v.asIdeal := hspan hq
    rw [pow_two] at hm
    exact (v.isPrime.mem_or_mem hm).elim id id
  apply HeightOneSpectrum.ext
  exact ((RingHom.ker_isMaximal_of_surjective ramMap ramMap_surj).eq_of_le v.isPrime.ne_top hle).symm

def ramResidue : ZMod 31 ≃+* IsLocalRing.ResidueField (BSDLift.Rv ramPlace) :=
  (RingHom.quotientKerEquivOfSurjective ramMap_surj).symm.trans (residueEquiv ramPlace)

theorem ram_product_native (hp:Nat.Prime 31) :
    kPoly ramPlace=ratProduct 31 hp := by
  have hk : kPoly ramPlace=1-C (traceInt 31 2605)*X+C (31:ℤ)*X^2 := by
    unfold kPoly
    have hw : (cmInt 2605).map (Int.castRingHom GPT6CM31TrueMaximalOrderBridge.K)=E2605_K31_GLOBAL := by
      change (cmInt 2605).map (Int.castRingHom GPT6CM31TrueMaximalOrderBridge.K) = (FearlessSquarefreeAnalytic.W 2605).baseChange GPT6CM31TrueMaximalOrderBridge.K
      rw [←cmInt_rat]
      unfold WeierstrassCurve.baseChange
      rw [WeierstrassCurve.map_map]
      congr 1 <;> exact RingHom.ext_int _ _
    rw [←hw]
    exact degreeOne_native ramPlace 31 2605 hp (by decide) (by decide) ramResidue
  unfold ratProduct
  dsimp only
  rw [rat_native_good 31 2605 hp (by decide) (by decide),rat_twist_31 hp,mul_one]
  exact hk

#print axioms ram_kernel_square
#print axioms ram_unique
#print axioms ramResidue
#print axioms ram_product_native
end
end BSDExcept
