import Supersingular
import TrueCM31LocalPolynomialExactNorm
import CountJoinSafe
namespace BSDPure
open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing Polynomial
open GPT6CM31AllInert GPT6CM31TrueMaximalOrderBridge GPT6CM31TrueF121
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩

theorem point_count_map_equiv {F G:Type*} [Field F] [Field G] [Finite F] [Finite G]
    (e:F≃+*G) (W:WeierstrassCurve F) (h:W.Δ≠0) :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
  have hm : (W.map e.toRingHom).Δ≠0 := by
    rw [map_Δ]
    exact (map_ne_zero e.toRingHom).mpr h
  rw [Affine.natCard_point_eq_one_add_equation _ hm,Affine.natCard_point_eq_one_add_equation _ h]
  congr 1
  apply Nat.card_congr
  exact (Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv)
    (fun xy => (W.toAffine.map_equation (f:=e.toRingHom) e.injective xy.1 xy.2).symm)).symm

variable (p:ℕ) (hp:p.Prime) (hm:p≡11[MOD372])
include hp hm

theorem progression_ge11 : 11≤p := by
  change p%372=11 at hm
  omega

theorem progression_count :
    Nat.card (E2605Integral.map (Int.castRingHom (CM31modp p))).toAffine.Point = (p+1)^2 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (∀ r:ZMod p,r^2 ≠ (-8:ZMod p)+1*r) := ⟨true_CM31_inert_no_polynomial_root p (BSDInfiniteKolyvagin.true_inert31_for_progression p hm)⟩
  letI : Fintype (CM31modp p) := Fintype.ofEquiv (ZMod p × ZMod p) (QuadraticAlgebra.equivProd (-8:ZMod p) 1).symm
  have hlarge := progression_ge11 p hp hm
  letI : CharP (CM31modp p) p := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) (CM31modp p)) p hp.ne_zero
  have hchar : ringChar (CM31modp p) = p := ringChar.eq _ p
  have hchar2 : ringChar (CM31modp p)≠2 := by omega
  have h2:(2:CM31modp p)≠0 := by
    intro he
    have hh : (2:ZMod p)=0 := congrArg QuadraticAlgebra.re he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hh
    exact (not_le_of_gt (show 2<p by omega)) (Nat.le_of_dvd (by decide) hd)
  have h4 : 4∣Fintype.card (ZMod p)+1 := by
    rw [ZMod.card]
    change p%372=11 at hm
    omega
  have hψ : (ZMod.stdAddChar : AddChar (ZMod p) ℂ)≠1 := by
    simpa only [AddChar.mulShift_one] using (ZMod.isPrimitive_stdAddChar p) (show (1:ZMod p)≠0 from one_ne_zero)
  have hn : (2605:ZMod p)≠0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2605 p).mp he
    exact true_Kolyvagin3_prime_coprime_bad_discriminant p hp hm (dvd_mul_of_dvd_right hd 2)
  have h := cm_count (-8:ZMod p) (1:ZMod p) hchar2 h2 h4 ZMod.stdAddChar hψ (2605:ZMod p) hn
  rw [ZMod.card] at h
  have he : E2605Integral.map (Int.castRingHom (CM31modp p)) =
      cm (-8:ZMod p) (1:ZMod p) ⟨(2605:ZMod p),0⟩ := by
    have hz : (⟨(2605:ZMod p),0⟩:CM31modp p)=(2605:CM31modp p) := by
      apply QuadraticAlgebra.ext
      · exact (QuadraticAlgebra.re_natCast 2605).symm
      · exact (QuadraticAlgebra.im_natCast 2605).symm
    rw [hz]
    apply WeierstrassCurve.ext <;> simp [E2605Integral,cm,WeierstrassCurve.map]
    norm_num
  rw [he]
  exact h

#print axioms point_count_map_equiv
#print axioms progression_count
end
end BSDPure
