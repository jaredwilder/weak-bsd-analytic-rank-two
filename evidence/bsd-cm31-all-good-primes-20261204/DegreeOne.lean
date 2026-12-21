import AllInertNative
/-! Genuine native rational and degree-one number-field Euler factors for the CM family. -/
namespace BSDLift
open WeierstrassCurve IsDedekindDomain Polynomial NumberField
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def cmInt (n:ℕ) : WeierstrassCurve ℤ := ⟨0,0,0,-(n:ℤ)^2,0⟩

theorem cmInt_map {L:Type*} [Field L] (n:ℕ) :
    (cmInt n).map (Int.castRingHom L) = curve (n:L) := by
  apply WeierstrassCurve.ext <;> simp [cmInt,curve,WeierstrassCurve.map]

theorem cmInt_rat (n:ℕ) :
    (cmInt n).map (Int.castRingHom ℚ) = FearlessSquarefreeAnalytic.W n := by
  apply WeierstrassCurve.ext <;> simp [cmInt,FearlessSquarefreeAnalytic.W,FearlessSquarefreeCoeff.EnQ,WeierstrassCurve.map]

theorem cmInt_disc (n:ℕ) : (cmInt n).Δ=64*(n:ℤ)^6 := by
  simp [cmInt,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

def ratIdeal (p:ℕ) : Ideal (RingOfIntegers ℚ) := Ideal.span {(p:RingOfIntegers ℚ)}

def ratQuotEquiv (p:ℕ) : ((RingOfIntegers ℚ) ⧸ ratIdeal p) ≃+* ZMod p :=
  (Ideal.quotientEquiv (ratIdeal p) (Ideal.span {(p:ℤ)}) Rat.ringOfIntegersEquiv (by
    simp [ratIdeal,Ideal.map_span])).trans (Int.quotientSpanNatEquivZMod p)

def ratPlace (p:ℕ) (hp:p.Prime) : HeightOneSpectrum (RingOfIntegers ℚ) :=
  ⟨ratIdeal p,by
    letI : Fact p.Prime := ⟨hp⟩
    exact ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
      (MulEquiv.isField (Field.toIsField (ZMod p)) (ratQuotEquiv p).toMulEquiv)).isPrime,
    by intro h; exact (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.span_singleton_eq_bot.mp h)⟩

def ratResidue (p:ℕ) (hp:p.Prime) :
    ZMod p ≃+* IsLocalRing.ResidueField (BSDLift.Rv (ratPlace p hp)) :=
  (ratQuotEquiv p).symm.trans (residueEquiv (ratPlace p hp))

def traceInt (p n:ℕ) : ℤ :=
  (p:ℤ)+1-Nat.card ((cmInt n).map (Int.castRingHom (ZMod p))).toAffine.Point

theorem degreeOne_native {K:Type*} [Field K] [NumberField K]
    (v:HeightOneSpectrum (RingOfIntegers K)) (p n:ℕ) (hp:p.Prime)
    (hlarge:3<p) (hgood:¬p∣n)
    (e:ZMod p ≃+* IsLocalRing.ResidueField (BSDLift.Rv v)) :
    (((cmInt n).map (Int.castRingHom K)).baseChange (BSDLift.Fv v)).localPolynomial (BSDLift.Rv v) =
      1-C (traceInt p n)*X+C (p:ℤ)*X^2 := by
  classical
  let R:=BSDLift.Rv v
  let L:=BSDLift.Fv v
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofEquiv (ZMod p) e.toEquiv
  let W':=(cmInt n).map (Int.castRingHom R)
  let Wp:=(cmInt n).map (Int.castRingHom (ZMod p))
  have hr : W'.map (IsLocalRing.residue R)=Wp.map e.toRingHom := by
    dsimp [W',Wp]
    rw [WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    congr 1 <;> exact RingHom.ext_int _ _
  have small (m:ℕ) (hm : 0 < m) (hmp : m < p) : (m:ZMod p)≠0 :=
    fun h=>(not_le_of_gt hmp) (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m p).mp h))
  have hn : (n:ZMod p)≠0 := fun h=>hgood ((ZMod.natCast_eq_zero_iff n p).mp h)
  have h2:(2:ZMod p)≠0 := small 2 (by decide) (by omega)
  have h3:(3:ZMod p)≠0 := small 3 (by decide) hlarge
  have hd:Wp.Δ≠0 := by
    dsimp [Wp]; rw [cmInt_map,curve_disc,show (64:ZMod p)=(2:ZMod p)^6 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hn)
  have hred:(W'.map (IsLocalRing.residue R)).Δ≠0 := by
    rw [hr,map_Δ]; exact (map_ne_zero e.toRingHom).mpr hd
  have hr2 : IsLocalRing.residue R (2:R)≠0 := by
    rw [map_ofNat]; intro h; exact h2 (e.injective (by simpa only [map_ofNat,map_zero] using h))
  have hr3 : IsLocalRing.residue R (3:R)≠0 := by
    rw [map_ofNat]; intro h; exact h3 (e.injective (by simpa only [map_ofNat,map_zero] using h))
  have hpoly:=native_good_poly (L:=L) R W' hred hr2 hr3
  dsimp at hpoly
  have hc : Nat.card (IsLocalRing.ResidueField R)=p :=
    (Nat.card_congr e.symm.toEquiv).trans (Nat.card_zmod p)
  have hpc : Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point=Nat.card Wp.toAffine.Point := by
    rw [hr]; exact BSDPure.point_count_map_equiv e Wp hd
  rw [hc,hpc] at hpoly
  have hw : ((cmInt n).map (Int.castRingHom K)).baseChange L = W'.baseChange L := by
    dsimp [W']; rw [WeierstrassCurve.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    congr 1 <;> exact RingHom.ext_int _ _
  rw [hw,hpoly]
  rfl

theorem rat_native_good (p n:ℕ) (hp:p.Prime) (hlarge:3<p) (hgood:¬p∣n) :
    let v:=ratPlace p hp
    ((FearlessSquarefreeAnalytic.W n).baseChange (BSDLift.Fv v)).localPolynomial (BSDLift.Rv v) =
      1-C (traceInt p n)*X+C (p:ℤ)*X^2 := by
  dsimp
  rw [←cmInt_rat]
  exact degreeOne_native (ratPlace p hp) p n hp hlarge hgood (ratResidue p hp)

#print axioms ratPlace
#print axioms ratResidue
#print axioms degreeOne_native
#print axioms rat_native_good
end
end BSDLift
